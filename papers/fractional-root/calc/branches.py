"""Fractional-root branch assignment, clustering and coincidence calibration.

Reads results/spectra_inventory.csv (measured by measure_spectra.py) and the frozen
definitions in frozen.py. Writes results/branches.json, results/assignments.csv,
results/calibration.csv and results/graph.json. Deterministic: fixed seed, no network.
"""

import itertools
import json
import math
from pathlib import Path

import numpy as np
import pandas as pd

import frozen as F

HERE = Path(__file__).resolve().parent
RES = HERE.parent / "results"
CHECKS = []


def check(name, cond, detail=""):
    CHECKS.append({"check": name, "pass": bool(cond), "detail": str(detail)})
    if not cond:
        raise AssertionError(f"{name}: {detail}")


# ------------------------------------------------------------------ spectra of quadratic forms
def norms(form, nmax):
    """Represented positive values <= nmax and their representation counts r(N) over Z^2."""
    if form is None:
        return {n: 1 for n in range(1, nmax + 1)}
    B = int(math.isqrt(nmax)) + 1
    r = {}
    for a in range(-B, B + 1):
        for b in range(-B, B + 1):
            n = form(a, b)
            if 0 < n <= nmax:
                r[n] = r.get(n, 0) + 1
    return dict(sorted(r.items()))


def ratio_set(form, nmax):
    ns = list(norms(form, nmax))
    return sorted({(nj / ni, ni, nj) for ni, nj in itertools.combinations(ns, 2)})


def branch_sets(nmax_primary=12):
    sets = {"H_CLE8 (2->3 only)": [(3 / 2, 2, 3)],
            "H_P05 (2-3-6 scale set)": [(l * l, None, None) for l in F.P05_LAMBDA]}
    for nm in F.N_MAX_LEVELS:
        sets[f"H_OPEN a2+2b2, N<={nm}"] = ratio_set(F.FORMS["a2+2b2"], nm)
    for name, form in F.FORMS.items():
        if name != "a2+2b2":
            sets[f"ALT {name}, N<={nmax_primary}"] = ratio_set(form, nmax_primary)
    return sets


# ------------------------------------------------------------------ observations
inv = pd.read_csv(RES / "spectra_inventory.csv")
obs = []
for name, g in inv.groupby("spectrum", sort=False):
    g = g.set_index("bins")
    p = g.loc[F.PRIMARY_BINS]
    spread = g.k_best.max() - g.k_best.min()
    eligible = bool(spread <= 2 * g.sigma_k.max() and p.k_best > F.K_RANGE_NULL[0])
    obs.append(dict(system=name, kind="atomic", k=p.k_best, sigma_k=p.sigma_k, k_spread=spread,
                    eligible=eligible, cox_p_any_160=p.cox_p_any, n_lines=int(p.n_lines),
                    phase_160=p.phase, amplitude_160=p.amplitude,
                    phase_circ_sd=float(np.sqrt(-2 * np.log(abs(np.mean(np.exp(1j * g.phase.to_numpy()))))))))
obs.append(dict(system="GWTC", kind="gravitational", k=F.K_GWTC, sigma_k=F.SIGMA_K_GWTC, k_spread=np.nan,
                eligible=True, cox_p_any_160=np.nan, n_lines=344, phase_160=np.nan, amplitude_160=np.nan,
                phase_circ_sd=np.nan))
O = pd.DataFrame(obs)
O["lam2"] = [F.lam2_of_k(k) for k in O.k]
O["lam"] = np.sqrt(O.lam2)
O["sigma_lnlam2"] = [F.sigma_lnlam2(k, s) for k, s in zip(O.k, O.sigma_k)]
elig = O[O.eligible].reset_index(drop=True)
check("eligible set is Fe II, Ti I, Co II and GWTC", sorted(elig.system) == sorted(["Fe_II", "Ti_I", "Co_II", "GWTC"]),
      sorted(elig.system))

SETS = branch_sets()


def nearest(lam2, sig, S):
    r = np.array([s[0] for s in S])
    d = np.log(lam2) - np.log(r)
    i = int(np.argmin(np.abs(d)))
    return S[i], d[i], d[i] / sig


rows = []
for _, o in O.iterrows():
    for hname, S in SETS.items():
        (r, ni, nj), d, z = nearest(o.lam2, o.sigma_lnlam2, S)
        rows.append(dict(system=o.system, eligible=o.eligible, hypothesis=hname, k_obs=o.k, lam_obs=o.lam,
                         lam2_obs=o.lam2, branch_lam2=r, N_i=ni, N_j=nj, branch_lam=math.sqrt(r),
                         branch_k=4 * math.pi / math.log(r), dlnlam2=d, z=z, hit=abs(z) <= F.Z_HIT))
AS = pd.DataFrame(rows)
AS.to_csv(RES / "assignments.csv", index=False, float_format="%.10g")

# ------------------------------------------------------------------ calibration
rng = np.random.default_rng(F.SEED)
lo, hi = np.log(F.K_RANGE_NULL[0]), np.log(F.K_RANGE_NULL[1])
cal = []
for hname, S in SETS.items():
    r = np.log(np.array(sorted({s[0] for s in S})))
    per = {}
    for _, o in elig.iterrows():
        kk = np.exp(rng.uniform(lo, hi, F.N_MC))
        sig = 4 * np.pi * o.sigma_k / kk ** 2           # same sigma_k, propagated at each drawn k
        x = 4 * np.pi / kk
        j = np.searchsorted(r, x)
        dmin = np.minimum(np.abs(x - r[np.clip(j - 1, 0, len(r) - 1)]), np.abs(x - r[np.clip(j, 0, len(r) - 1)]))
        per[o.system] = float(np.mean(dmin <= F.Z_HIT * sig))
    hits = AS[(AS.hypothesis == hname) & AS.eligible]
    nhit = int(hits.hit.sum())
    # Poisson-binomial probability of >= nhit hits among the 4 eligible systems
    probs = [per[s] for s in elig.system]
    dist = np.array([1.0])
    for p in probs:
        dist = np.convolve(dist, [1 - p, p])
    p_ge = float(dist[nhit:].sum())
    cal.append(dict(hypothesis=hname, n_ratios=len({s[0] for s in S}), hits=nhit,
                    hit_systems=";".join(hits[hits.hit].system), p_chance_ge_hits=p_ge,
                    **{f"p_hit_{s}": per[s] for s in elig.system}))
CAL = pd.DataFrame(cal)
CAL.to_csv(RES / "calibration.csv", index=False, float_format="%.6g")

# Does a2+2b2 discriminate? Compare hit counts across forms at the primary cap.
prim = CAL[CAL.hypothesis.str.contains("N<=12")]
best_alt = prim[~prim.hypothesis.str.contains("a2\\+2b2")].hits.max()
own = int(prim[prim.hypothesis.str.contains("a2\\+2b2")].hits.iloc[0])

# ------------------------------------------------------------------ clustering of all 17 atomic peaks
atom = O[O.kind == "atomic"]
x_all = 4 * np.pi / atom.k.to_numpy()
x_all = x_all[np.isfinite(x_all) & (atom.k.to_numpy() >= F.K_RANGE_NULL[0])]
r12 = np.log(np.array(sorted({s[0] for s in SETS["H_OPEN a2+2b2, N<=12"]})))
keep = atom.k.to_numpy() >= F.K_RANGE_NULL[0]
sigk_all = atom.sigma_k.to_numpy()[keep]
sig_all = np.array([F.sigma_lnlam2(k, s) for k, s in zip(atom.k.to_numpy()[keep], sigk_all)])


def count_hits(x, sig):
    return int(sum(np.min(np.abs(xi - r12)) <= F.Z_HIT * si for xi, si in zip(x, sig)))


obs_hits_all = count_hits(x_all, sig_all)
null_hits = []
for _ in range(20_000):
    kk = np.exp(rng.uniform(lo, hi, len(x_all)))
    null_hits.append(count_hits(4 * np.pi / kk, 4 * np.pi * sigk_all / kk ** 2))
null_hits = np.array(null_hits)
p_cluster = float(np.mean(null_hits >= obs_hits_all))

# ------------------------------------------------------------------ transition graph
N12 = norms(F.FORMS["a2+2b2"], 12)
edges = [dict(N_i=a, N_j=b, lam=math.sqrt(b / a), k=4 * math.pi / math.log(b / a), integer_step=(b % a == 0))
         for a, b in itertools.combinations(N12, 2)]
used = {(2, 3): "Fe II candidate", (3, 11): "GWTC candidate"}
for e in edges:
    e["candidate"] = used.get((e["N_i"], e["N_j"]), "")
# composition: lambda_{2,3} lambda_{3,11} = lambda_{2,11}
comp = math.sqrt(3 / 2) * math.sqrt(11 / 3)
check("composition lambda_23 * lambda_3,11 = lambda_2,11", abs(comp - math.sqrt(11 / 2)) < 1e-15, comp)
check("degeneracy r(2)=2, r(3)=4, r(11)=4 over Z^2", (N12[2], N12[3], N12[11]) == (2, 4, 4), (N12[2], N12[3], N12[11]))
check("3/2 is not an integer step and 11/3 is not an integer step", (3 % 2, 11 % 3) == (1, 2))
graph = dict(nodes={str(n): {"r": c} for n, c in N12.items()}, edges=edges,
             composed_chain={"path": [2, 3, 11], "lam_2_11": math.sqrt(11 / 2), "k_2_11": 4 * math.pi / math.log(11 / 2)},
             note="Edges are all ordered pairs of represented norms <= 12. No existing WCT result removes any edge; "
                  "'integer_step' marks ratios reachable by multiplying by one Gaussian-type element (TORUS.md mechanism).")
(RES / "graph.json").write_text(json.dumps(graph, indent=2) + "\n")

# ------------------------------------------------------------------ summary checks
fe = AS[(AS.system == "Fe_II") & (AS.hypothesis == "H_CLE8 (2->3 only)")].iloc[0]
gw = AS[(AS.system == "GWTC") & (AS.hypothesis == "H_OPEN a2+2b2, N<=12")].iloc[0]
check("Fe II nearest CLE8 branch is 3/2", fe.branch_lam2 == 1.5)
check("GWTC nearest N<=12 branch is 11/3", (gw.N_i, gw.N_j) == (3, 11), (gw.N_i, gw.N_j))
check("GWTC is not on the CLE8 branch", not AS[(AS.system == "GWTC") & (AS.hypothesis == "H_CLE8 (2->3 only)")].hit.iloc[0])

gw_sens = {}
for s in (F.SIGMA_K_GWTC,) + F.SIGMA_K_GWTC_ALT:
    gw_sens[str(s)] = (math.log(F.lam2_of_k(F.K_GWTC)) - math.log(11 / 3)) / F.sigma_lnlam2(F.K_GWTC, s)

summary = dict(
    eligible=elig[["system", "k", "sigma_k", "lam", "lam2", "sigma_lnlam2", "cox_p_any_160"]].to_dict("records"),
    ineligible=O[~O.eligible].system.tolist(),
    discrimination=dict(a2_2b2_hits_N12=own, best_alternative_hits_N12=int(best_alt),
                        a2_2b2_outperforms=bool(own > best_alt)),
    clustering_all_atomic=dict(n=int(len(x_all)), hits_within_2sigma_N12=obs_hits_all,
                               null_mean=float(null_hits.mean()), p_ge=p_cluster),
    gwtc_z_vs_11_3_by_sigma_k=gw_sens,
    phases={o.system: dict(phase_160=o.phase_160, circ_sd_3bins=o.phase_circ_sd) for _, o in O[O.kind == "atomic"].iterrows()},
)
(RES / "branches.json").write_text(json.dumps(summary, indent=2, default=float) + "\n")
(RES / "branches_checks.json").write_text(json.dumps(CHECKS, indent=2) + "\n")
print(CAL[["hypothesis", "n_ratios", "hits", "hit_systems", "p_chance_ge_hits"]].to_string(index=False))
print(json.dumps(summary["discrimination"]), json.dumps(summary["clustering_all_atomic"]))
print(f"branches: {sum(c['pass'] for c in CHECKS)}/{len(CHECKS)} checks passed")
