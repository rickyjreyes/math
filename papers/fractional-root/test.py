"""Regression tests for the fractional-root investigation (run from papers/fractional-root)."""
import json
import math
import sys
from pathlib import Path

import pandas as pd

sys.path.insert(0, "calc")
import frozen as F  # noqa: E402

R = Path("results")
inv = pd.read_csv(R / "spectra_inventory.csv")
A = pd.read_csv(R / "assignments.csv")
C = pd.read_csv(R / "calibration.csv")
B = json.loads((R / "branches.json").read_text())
G = json.loads((R / "graph.json").read_text())
n = 0


def t(name, cond):
    global n
    assert cond, name
    n += 1


# inventory
t("17 spectra x 3 binnings", inv.shape[0] == 51 and inv.spectrum.nunique() == 17)
t("Fe II reproduces the frozen k at all binnings", (inv[inv.spectrum == "Fe_II"].k_best.sub(31.3265306122449).abs() < 1e-8).all())
t("every row carries a source hash", inv.source_sha256.str.len().eq(16).all())
fe160 = inv[(inv.spectrum == "Fe_II") & (inv.bins == 160)].iloc[0]
t("Fe II deltaD(160) = 315.7277", abs(fe160.deltaD_max - 315.7276606) < 1e-4)

# scale-winding map, recomputed independently
t("lambda(k_ref) = 1.2221000559", abs(math.exp(2 * math.pi / 31.3265306122449) - 1.2221000558845319) < 1e-15)
t("k(sqrt(3/2)) = 30.992483", abs(4 * math.pi / math.log(1.5) - 30.99248335569949) < 1e-9)
t("k(sqrt(11/3)) = 9.671773", abs(4 * math.pi / math.log(11 / 3) - 9.671773407215898) < 1e-12)
t("lambda(9.7) = 1.9112377", abs(math.exp(2 * math.pi / 9.7) - 1.911237738099027) < 1e-12)

# eligibility and assignments
t("eligible = Fe II, Ti I, Co II, GWTC", sorted(x["system"] for x in B["eligible"]) == ["Co_II", "Fe_II", "GWTC", "Ti_I"])
t("14 of 17 atomic spectra have no bin-stable peak", len(B["ineligible"]) == 14)


def z(sys_, h):
    return A[(A.system == sys_) & (A.hypothesis == h)].iloc[0]


t("Fe II misses sqrt(3/2) beyond 2 sigma", -2.2 < z("Fe_II", "H_CLE8 (2->3 only)").z < -2.0)
t("Co II misses sqrt(3/2) on the other side, ~3 sigma", 3.0 < z("Co_II", "H_CLE8 (2->3 only)").z < 3.1)
g = z("GWTC", "H_OPEN a2+2b2, N<=12")
t("GWTC nearest N<=12 ratio is 11/3", (g.N_i, g.N_j) == (3, 11) and abs(g.z) < 0.2)
t("Ti I nearest N<=12 ratio is 11/8", tuple(z("Ti_I", "H_OPEN a2+2b2, N<=12")[["N_i", "N_j"]]) == (8, 11))

# calibration
row = lambda h: C[C.hypothesis == h].iloc[0]
t("CLE8 and P05 sets hit nothing", row("H_CLE8 (2->3 only)").hits == 0 and row("H_P05 (2-3-6 scale set)").hits == 0)
t("open N<=12 hits are consistent with chance (p > 0.3)", row("H_OPEN a2+2b2, N<=12").p_chance_ge_hits > 0.3)
t("a2+2b2 does not outperform unrestricted integers", not B["discrimination"]["a2_2b2_outperforms"])
t("all-integer control matches the same hits", row("ALT all integers, N<=12").hits == row("H_OPEN a2+2b2, N<=12").hits)
t("no clustering of the 16 in-range atomic peaks", B["clustering_all_atomic"]["p_ge"] > 0.5)

# graph and algebra
t("composition holds exactly", abs(math.sqrt(1.5) * math.sqrt(11 / 3) - G["composed_chain"]["lam_2_11"]) < 1e-15)
t("5 and 7 absent from the a2+2b2 nodes", "5" not in G["nodes"] and "7" not in G["nodes"])
t("candidate edges are not integer steps", all(not e["integer_step"] for e in G["edges"] if e["candidate"]))
t("branch width is frozen at 2 sigma", F.Z_HIT == 2.0)
print(f"test.py: {n}/{n} passed")
