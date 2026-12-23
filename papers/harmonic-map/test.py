"""Regression tests for the harmonic-subharmonic map investigation (run from papers/harmonic-map)."""
import json
import math
from fractions import Fraction
from pathlib import Path

R = Path("results")
O = json.loads((R / "reconstruction.json").read_text())
S = json.loads((R / "sectors.json").read_text())
n = 0


def t(name, cond):
    global n
    assert cond, name
    n += 1


# Reconstruction of the original map
t("archived CSV reproduced", O["csv_max_rel_diff"] < 1e-9)
t("CSV has n<=150, k<=6", O["csv_nmax"] == 150 and O["csv_kmax"] == 6)
t("559 distinct modes in 885 rows", O["csv_distinct_h"] == 559 and O["csv_duplicate_rows"] == 326)
t("light sector reached only by h=1,2,3", O["routing_light_h"] == ["1", "2", "3"])
t("middle sector is five hand-listed indices", O["routing_middle_h"] == ["12", "19", "53", "73", "91"])
t("no non-integer h in light or middle", O["noninteger_h_in_light_or_middle"] == 0)
t("Table 13 reproduced", all(r["agrees_4dp"] for r in O["table13"]))
t("Table 13 uses k>1 once, at (5,3)", O["table13_entries_with_k_gt_1"] == [[5, 3]] and O["table13_max_k"] == 3)
t("down quark needs depth 3, depths 3-7 identical",
  len({round(O["down_quark_rel_err_by_depth"][str(d)], 12) for d in range(3, 8)}) == 1
  and abs(O["down_quark_rel_err_by_depth"]["2"]) > 0.2)
t("deeper subharmonics would fit the down quark better",
  abs(O["down_quark_rel_err_by_depth"]["11"]) < abs(O["down_quark_rel_err_by_depth"]["6"]))
t("labels identical for depths 3-6", O["labels_unchanged_from_depth_3_to_6"])
t("topo one period", O["topo_values_0_11"][:6] == [-1, 0, 1, 1, 0, -1])
t("topo period 6, antiperiod 3", O["topo_period_6"] and O["topo_antiperiod_3"])
t("topo is the sixth-root character", O["topo_equals_sixth_root_character"])
t("topo at subharmonics leaves {-1,0,1}", O["topo_at_subharmonics_not_in_Z6_image"] == O["topo_at_subharmonics_count"] > 0)
t("base term within [m0/2, m0]", abs(O["base_term_range_MeV"][1] - 0.3877) < 1e-12)
t("all 12 targets exceed m0", O["sm_targets_above_m0"] == 12)
t("343 of 723 modes clipped", O["modes"] == 723 and O["modes_clipped_at_floor"] == 343)
t("5 is in the depth set but not a lattice order", O["depth_members_not_lattice_orders"] == [5])
t("4 and 5 are not hexagonal orders", O["depth_members_not_hexagonal_orders"] == [4, 5])

# Double-cover sectors
sec = S["sectors"]
t("double cover = union of sectors", S["double_cover_equals_union_of_sectors"])
t("AA levels 3,11,19,27", sec["AA"]["first_levels_4N"][:4] == [3, 11, 19, 27] and sec["AA"]["residue"] == [3])
t("AP levels 1,9", sec["AP"]["first_levels_4N"][:2] == [1, 9] and sec["AP"]["residue"] == [1])
t("PA levels 2,6", sec["PA"]["first_levels_4N"][:2] == [2, 6])
t("PP zero mode then 4,8", sec["PP"]["zero_mode"] and sec["PP"]["first_levels_4N"][:2] == [4, 8])
t("AA ground k = 4pi/ln(11/3)", abs(sec["AA"]["k_ground"] - 4 * math.pi / math.log(11 / 3)) < 1e-12)
t("energy minimum is PP", S["energy_minimum_sector"] == "PP")
t("GWTC nearest AA, z=0.17", S["targets"]["GWTC"]["nearest"] == "AA"
  and abs(S["targets"]["GWTC"]["by_sector"]["AA"]["z"] - 0.170) < 1e-3)
t("Fe II and CMS hit no sector", not S["targets"]["Fe II"]["hit_2sigma"] and not S["targets"]["CMS"]["hit_2sigma"])
t("ground-rule chance 0.101 at frozen sigma", abs(S["chance_ground_rule"]["0.166"] - 0.10085) < 1e-4)
t("LHCb = CMS/2", S["lhcb_is_cms_over_2"])
t("historical k ratios not closer to n/j than chance",
  all(v["chance_as_close_uniform_1_5"] > 0.3 for v in S["harmonic_ratio_test"].values()))
t("branch log ratios irrational-looking (not small n/j)",
  all(Fraction(x).limit_denominator(6) != Fraction(x).limit_denominator(10**6) for x in S["branch_log_ratios"].values()))
t("all script checks pass", all(O["checks"].values()) and all(S["checks"].values()))
print(f"test.py: {n}/{n} passed")
