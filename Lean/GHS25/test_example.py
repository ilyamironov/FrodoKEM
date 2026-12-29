"""Regression tests for the numerical example. No hard-coded LWE advantage."""
import subprocess
import sys
import unittest
from pathlib import Path
from decimal import Decimal, localcontext
from Correctness.comparison import CASES, PROFILES, display, losses
from example import FAIL, TOTAL, bits, budgets, decision_coefficients, terms
from check_tables import SOURCE, check_tex


class SummaryTests(unittest.TestCase):
    def test_report_mutations(self):
        source = SOURCE.read_text(encoding="utf-8")
        check_tex(source)
        for before, after in (
            ("61.19&", "61.18&"),
            ("Lean one pass", "Lean amplified"),
            (r"$4rP$&\vac", r"$4P$&\vac"),
            (r"$4\sqrt{rP}$", "$4rP$"),
            (r"&\vac&", "&0.00&"),
            (r"\textbf{---}", r"\textbf{0.00}"),
            (r"\hh{Frodo-976}", r"\hh{Frodo-640}"),
            ("$(2^{32},2^{64})$", "$(2^{30},2^{64})$"),
        ):
            with self.subTest(before=before):
                self.assertIn(before, source)
                with self.assertRaises(AssertionError):
                    check_tex(source.replace(before, after, 1))

    def test_optimized_check_stops(self):
        for name in ("check_tables.py", "check_pdf.py"):
            with self.subTest(name=name):
                run = subprocess.run([sys.executable, "-BO", str(SOURCE.with_name(name))],
                                     capture_output=True, text=True)
                self.assertNotEqual(run.returncode, 0)
                self.assertIn("PYTHONOPTIMIZE", run.stderr)


class ExampleTests(unittest.TestCase):
    def test_seeded_table(self):
        # Use w = q_XOF = 2^40 with the derived monitor and selector caps.
        rows = ("Correctness and spread", "Simulation cost", "Oracle and salt loss",
                "Guessing", "Repeated seeds", "Coherent table queries", "Total excluding LWE")
        for amplified, expected in [
            (False, ("23.70", "65.00", "78.84", "39.83", "22.42", "30.25", "21.91")),
            (True, ("23.70", "65.00", "78.84", "37.42", "64.00", "27.83", "23.62")),
        ]:
            v, coefficients, length = terms(2**32, 2**64, amplified, w=2**40, method="union")
            self.assertEqual(tuple(bits(v[key]) for key in rows), expected)
            self.assertEqual(length, 3_632_374)
            if amplified:
                self.assertEqual(coefficients, (2**36, 2**100))

    def test_single_target(self):
        for amplified, total in [(False, "39.83"), (True, "37.42")]:
            values, _, _ = terms(1, 1, amplified, w=2**40)
            self.assertEqual(values["Repeated seeds"], 0)
            self.assertEqual(values["Public-key collision"], 0)
            self.assertEqual(bits(values["Total excluding LWE"]), total)

    def test_matrix_collision_does_not_underflow(self):
        for n, exponent in ((640, 6143938), (976, 15241154), (1344, 28901314)):
            values, _, _ = terms(2**32, 2**64, False, profile=n)
            collision = values["Public-key collision"]
            self.assertGreater(collision, 0)
            self.assertEqual(bits(collision), f"{exponent}.00")

    def test_key_reuse_and_pass_budget(self):
        for amplified in (False, True):
            _, single, _ = terms(7, 1, amplified, w=2, xof_queries=4)
            v, many, _ = terms(7, 5, amplified, w=2, xof_queries=4)
            self.assertEqual(many, (single[0], 5 * single[1]))
            w, _, _ = terms(7, 5, amplified, w=2, xof_queries=12)
            with localcontext() as ctx:
                ctx.prec = 180
                ratio = w["Coherent table queries"] / v["Coherent table queries"]
                self.assertLess(abs(ratio - 4), Decimal("1e-170"))

    def test_correctness_certificates(self):
        subprocess.run([sys.executable, "-B", str(Path(__file__).with_name("Correctness") / "check.py")],
                       check=True, stdout=subprocess.DEVNULL)

    def test_full_budget(self):
        # Intercepts only. The three decision gaps are separate inputs.
        u, c, w = 2**32, 2**64, 2**64
        wide = u*c + 3*w
        self.assertEqual(budgets(w, w), (w, 6*w))
        self.assertEqual(budgets(w, wide), (wide, 2*(u*c + 5*w)))
        for seeded, q, method, expected in (
            (False, None, "union",    "- - 36.60 36.60 89.50 89.50"),
            (False, None, "worst",    "- - 44.93 44.92 96.40 96.40"),
            (False, None, "selector", "- - 55.83 53.41 118.98 117.21"),
            (True,  None, "union",    "- - 36.60 36.60 89.50 89.50"),
            (True,  None, "worst",    "- - 44.93 44.92 96.40 96.40"),
            (True,  None, "selector", "- - 55.83 53.41 118.98 117.21"),
            (True,  wide, "union",    "- - 25.41 23.00 89.50 89.50"),
            (True,  wide, "worst",    "- - 25.42 23.00 96.40 96.40"),
            (True,  wide, "selector", "- - 25.42 23.00 118.98 117.21"),
        ):
            results = []
            for n in PROFILES:
                for amp in (False, True):
                    v, pair, length = terms(u, c, amp, profile=n, seeded=seeded,
                                            method=method, xof_queries=q)
                    self.assertEqual(length, 14_878_203_148)
                    results.append(display(v[TOTAL]))
                    x, y, z = decision_coefficients(u, v, pair, method)
                    self.assertEqual((x, y), (2**36, 2**100) if amp else (48*w*u, 48*w*u*c))
                    self.assertEqual(z, 2*u*v[FAIL] if method == "selector" else 0)
            self.assertEqual(results, expected.replace("-", "vacuous").split())

    def test_revisited_budget(self):
        for method, expected in (("worst", ("35.03", "22.41", "27.82")),
                                 ("selector", ("55.35", "22.41", "27.83"))):
            one, amp = [terms(2**32, 2**64, a, w=2**40, method=method)[0] for a in (False, True)]
            self.assertEqual((bits(one[FAIL]), bits(one[TOTAL]), bits(amp[TOTAL])), expected)

    def test_selector_scope(self):
        for u, cap in ((1, 0), (2**32, -1), (2**32, 2**96 + 3*2**64 + 1)):
            with self.assertRaises(ValueError):
                terms(u, 1, True, method="selector", xof_queries=cap)
        terms(2**32, 1, True, method="selector", seeded=False)
        with self.assertRaises(ValueError):
            terms(2**32, 1, True, method="selector", xof_queries=0, seeded=False)

    def test_xof_budget(self):
        self.assertEqual(budgets(2, 0), (0, 8))
        self.assertEqual(budgets(0, 99), (99, 198))
        for bad in (-1, 0.1, True):
            with self.assertRaises(ValueError):
                budgets(0, bad)
            with self.assertRaises(ValueError):
                budgets(bad, 0)
        u, c = 2**32, 2**64
        for amp in (False, True):
            default = terms(u, c, amp, method="selector")
            self.assertEqual(default, terms(u, c, amp, method="selector", xof_queries=2**64))
            wide = terms(u, c, amp, method="selector", xof_queries=2**96 + 3*2**64)
            self.assertGreater(wide[0][FAIL], default[0][FAIL])
            key = "Coherent table queries"
            self.assertEqual(bits(default[0][key]), "-44.17" if amp else "-41.75")
            self.assertEqual(bits(wide[0][key]), "-105.00" if amp else "-102.58")

    def test_cli(self):
        cmd = [sys.executable, "-B", str(Path(__file__).with_name("example.py")),
               "--profile", "640", "--method", "selector", "--log2-w", "2"]
        for args in (["--log2-xof", "3"], ["--xof-queries", "8"]):
            report = subprocess.check_output(cmd + args, text=True)
            self.assertIn("q_XOF = 8, b_K = 8, b = 32", report)
        for args in (["--fresh", "--xof-queries", "0"], ["--log2-xof", "-1"],
                     ["--xof-queries", "-1"], ["--log2-xof", "4", "--xof-queries", "2"]):
            result = subprocess.run(cmd + args, capture_output=True)
            self.assertEqual(result.returncode, 2)

    def test_domain(self):
        for args in [(0, 1), (1, 0), (-1, 1), (2**384, 2)]:
            with self.assertRaises(ValueError):
                terms(*args, False)
        for args in (dict(w=0), dict(profile=42), dict(method="unknown"), dict(xof_queries=-1)):
            with self.assertRaises(ValueError):
                terms(1, 1, False, **args)


class ComparisonTests(unittest.TestCase):
    prior_cases = ((1, 1), (2**32, 1), (1, 2**64), (2**32, 2**64))

    def test_page_one(self):
        # Each profile has the same three columns. A dash means loss >= 1/2.
        self.assertEqual(tuple(PROFILES), (640, 976, 1344))
        self.assertEqual(CASES, ((1, 1), (1, 2**64), (2**32, 2**64)))
        expected = {
            "ROM printed 1+3":   "61.19 61.19 53.03   125.19 125.19 110.93   187.11 187.11 162.40",
            "ROM printed 7+8":   "61.41 61.19 53.03   125.41 125.19 110.93   187.16 187.11 162.40",
            "ROM direct":        "63.41 63.00 54.03   127.41 127.00 111.93   188.32 188.27 163.40",
            "QROM printed 5+6+11":  "- - -   28.42 28.42 28.41   60.42 60.42 60.42",
            "QROM repriced finder": "- - -   28.42 28.42 -       60.42 60.42 32.08",
            "QROM one pass":        "- - -   55.83 55.83 44.93   119.44 119.44 96.40",
            "QROM amplified":       "- - -   53.41 53.41 44.92   117.33 117.33 96.40",
        }
        columns = [losses(*case, profile=p) for p in PROFILES for case in CASES]
        self.assertEqual(list(columns[0]), list(expected))
        for row, values in expected.items():
            with self.subTest(row=row):
                self.assertEqual([display(col[row]) for col in columns],
                                 values.replace("-", "vacuous").split())

    def test_frodo640_at_40(self):
        expected = {
            "ROM printed 1+3": ("85.19", "65.70", "85.19", "65.70"),
            "ROM printed 7+8": ("85.41", "65.70", "64.00", "63.61"),
            "ROM direct": ("87.41", "66.70", "65.00", "64.61"),
            "QROM printed 5+6+11": ("20.42", "19.82", "20.42", "19.82"),
            "QROM repriced finder": ("20.42", "19.82", "7.38", "vacuous"),
            "QROM one pass": ("39.83", "23.70", "39.83", "23.70"),
            "QROM amplified": ("37.42", "23.70", "37.42", "23.70"),
        }
        columns = [losses(*case, w=2**40, improved=False) for case in self.prior_cases]
        self.assertEqual(list(columns[0]), list(expected))
        for row in expected:
            self.assertEqual(tuple(display(col[row]) for col in columns), expected[row])

    def test_frodo640_at_48(self):
        expected = {
            "ROM printed 1+3": ("77.19", "57.70", "77.19", "57.70"),
            "ROM printed 7+8": ("77.41", "57.70", "64.00", "57.68"),
            "ROM direct": ("79.41", "58.70", "65.00", "58.68"),
            "QROM printed 5+6+11": ("12.41", "5.37", "12.41", "5.37"),
            "QROM repriced finder": ("12.41", "5.37", "7.33", "vacuous"),
            "QROM one pass": ("23.83", "7.70", "23.83", "7.70"),
            "QROM amplified": ("21.42", "7.70", "21.42", "7.70"),
        }
        columns = [losses(*case, w=2**48, improved=False) for case in self.prior_cases]
        self.assertEqual(list(columns[0]), list(expected))
        for row in expected:
            self.assertEqual(tuple(display(col[row]) for col in columns), expected[row])

    def test_large_query_caps(self):
        # The full additive loss reaches 1/2 between 2^56 and 2^57.
        before = losses(2**32, 2**64, w=2**56)
        after = losses(2**32, 2**64, w=2**57)
        for name in ("QROM one pass", "QROM amplified"):
            self.assertLess(before[name], Decimal("0.5"))
            self.assertGreaterEqual(after[name], Decimal("0.5"))
        single = losses(1, 1, w=2**64)
        for name in single:
            if name.startswith("QROM"):
                self.assertEqual(display(single[name]), "vacuous")
        self.assertEqual(display(losses(2**32, 2**64, w=2**64)["ROM direct"]), "54.03")
        with self.assertRaises(ValueError):
            losses(1, 1, w=0)

    def test_generic_terms_against_seeded_example(self):
        # Before expansion, both formulas have exactly four common terms.
        with localcontext() as ctx:
            ctx.prec = 72
            for case in self.prior_cases:
                costs = losses(*case, w=2**40)
                for amp, label in [(False, "QROM one pass"), (True, "QROM amplified")]:
                    values, _, _ = terms(*case, amp, w=2**40)
                    common = sum(values[k] for k in ("Correctness and spread", "Simulation cost",
                                                     "Oracle and salt loss", "Guessing"))
                    self.assertLess(abs(common / costs[label] - 1), 10**-65)


if __name__ == "__main__":
    unittest.main()
