"""Independent consistency checks on the archived results (standard library only)."""

import cmath
import json
import math
import unittest
from pathlib import Path

R = Path(__file__).resolve().parent / "results"
J = lambda n: json.loads((R / f"{n}.json").read_text())
LN32 = math.log(1.5)


class Archive(unittest.TestCase):
    def test_every_script_check_passed(self):
        files = sorted(R.glob("*_checks.json"))
        self.assertEqual(len(files), 8)
        for p in files:
            rows = json.loads(p.read_text())
            self.assertTrue(rows and all(r["pass"] for r in rows), p.name)

    def test_chain(self):
        c = J("convention")
        kA, kG = float(c["k_A"]), float(c["k_G"])
        self.assertAlmostEqual(kA, 4 * math.pi / LN32, places=10)
        self.assertAlmostEqual(kA / kG, math.pi, places=12)
        self.assertAlmostEqual(kG * math.log(math.sqrt(1.5)), 2, places=12)
        self.assertAlmostEqual(float(c["P_G"]) / float(c["P_A"]), math.pi, places=12)
        self.assertAlmostEqual(float(c["lambda_G_hypothesis"]), 1.5 ** (math.pi / 2), places=12)
        self.assertAlmostEqual(float(c["observed_ratio"]) / math.pi - 1, 0.027994, places=6)

    def test_pi_free_counterexample(self):
        r = 4 * math.pi / LN32 / 9.763204350247179
        self.assertAlmostEqual(r, 3.17442, places=4)
        self.assertLess(abs(r / math.pi - 1), 0.011)

    def test_normalization_readings(self):
        from fractions import Fraction
        for row in J("normalization")["R14_readings_at_s_half"]:
            x = float(Fraction(row["x"]))
            self.assertAlmostEqual(float(Fraction(row["f_p"])), x / (1 + x), places=12)
            self.assertAlmostEqual(float(Fraction(row["delta_lock"])), 2 / 3 * x / (1 + x), places=12)
            self.assertAlmostEqual(float(row["R16_k"]), 2 * math.pi / math.log(math.sqrt(1 + x)), places=6)
            self.assertAlmostEqual(float(row["R14_k"]), 2 * math.pi / math.log(math.sqrt(1 + 3 * x + x * x)), places=6)

    def test_indicial_roots(self):
        lin = J("monodromy")["linearization"]
        polys = {("d=5, beta sign +", "amplitude"): [1, 2, -5, -6, 24],
                 ("d=5, beta sign +", "phase"): [1, 2, -5, -6, 8],
                 ("d=3, beta sign -", "amplitude"): [1, -2, -1, 2, -72],
                 ("d=3, beta sign -", "phase"): [1, -2, -1, 2, -24]}
        for (case, mode), cs in polys.items():
            for z in lin[case][mode]["roots"]:
                p = complex(z.replace("*I", "j").replace(" ", ""))
                val = sum(c * p ** (4 - i) for i, c in enumerate(cs))
                self.assertLess(abs(val), 1e-8, (case, mode, z))
        self.assertAlmostEqual(float(lin["d=3, beta sign -"]["phase"]["nu"][0]), math.sqrt(15) / 2, places=10)
        self.assertAlmostEqual(float(lin["d=3, beta sign -"]["amplitude"]["nu"][0]),
                               math.sqrt(4 * math.sqrt(73) - 5) / 2, places=10)
        self.assertGreater(4 / LN32, 8)

    def test_density_records(self):
        for r in J("torus_spectrum")["density"]["record_setters"]:
            err = abs(r["a"] * math.log(2) + r["b"] * math.log(3) - math.pi * LN32)
            self.assertAlmostEqual(err, float(r["abs_error"]), delta=max(1e-9, 1e-3 * err))
        k = 2 * math.pi / math.log(math.sqrt(32 / 9))
        self.assertAlmostEqual(k, 9.906392, places=5)
        self.assertLess(abs(k / (4 / LN32) - 1), 0.0045)

    def test_weyl(self):
        for row in J("torus_spectrum")["weyl"]["rows"]:
            self.assertAlmostEqual(float(row["pi_X_over_sqrt2"]), math.pi * row["X"] / math.sqrt(2), places=3)
            self.assertLess(abs(row["count"] / (math.pi * row["X"] / math.sqrt(2)) - 1), 5e-4)

    def test_nist_secondary(self):
        d = J("nist_secondary")
        for r in d["rows"]:
            self.assertAlmostEqual(r["ratio"], r["k_primary"] / r["k_secondary"], places=12)
            self.assertAlmostEqual(r["lambda_secondary"], math.exp(2 * math.pi / r["k_secondary"]), places=12)
        frozen = [r for r in d["rows"] if r["sigma_bins"] == d["frozen_width"]][0]
        self.assertAlmostEqual(frozen["ratio"], 3.20007, places=4)
        best = min(d["rows"], key=lambda r: abs(r["ratio"] - 3.229539238375763))
        self.assertLess(abs(best["ratio"] / 3.229539238375763 - 1), 5e-4)

    def test_monodromy_modulus(self):
        s, nu, L, th = 0.3, 1.7, 0.9, 2.2
        z = cmath.exp((s + 1j * nu) * (L + 1j * th))
        self.assertAlmostEqual(abs(z), math.exp(s * L - nu * th), places=12)
        z2 = cmath.exp((s + 1j * nu) * (L + 1j * (th + math.pi)))
        self.assertAlmostEqual(abs(z2) / abs(z), math.exp(-nu * math.pi), places=12)


if __name__ == "__main__":
    unittest.main(verbosity=2)
