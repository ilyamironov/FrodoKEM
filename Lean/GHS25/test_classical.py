"""Check both classical rejection variants with fresh words and a shared table."""
import unittest
from decimal import Decimal as D, localcontext

from classical import USERS, WIDE_CAP, classical, ex, explicit, table_costs
from Correctness.comparison import CASES


class ClassicalTests(unittest.TestCase):
    def test_tables(self):
        # Single-key loss, multi-key maximum and selected losses, log2 coefficient.
        for n, one, worst, selected, log_coefficient in [
            (640, "63.41", "54.03", "63.41", "-41.352"),
            (976, "127.41", "111.93", "127.41", "-102.276"),
            (1344, "188.32", "163.40", "187.07", "-154.141"),
        ]:
            for u, c in CASES:
                old, event, chosen, coeff = classical(n, u, c)
                self.assertLessEqual(chosen, event)
                if u == 1:
                    self.assertEqual(coeff, 0)
                    self.assertEqual(chosen, event)
                    self.assertEqual(f"{ex(chosen):.2f}", one)
                    with localcontext() as ctx:
                        ctx.prec = 110
                        k = {640: 128, 976: 192, 1344: 256}[n]
                        self.assertLess(abs((old-event)*2**(k+1)/c - 1), D("1e-80"))
                    continue
                self.assertEqual(u, USERS)
                self.assertEqual(f"{ex(event):.2f}", worst)
                self.assertEqual(f"{ex(chosen):.2f}", selected)
                self.assertEqual(f"{-ex(coeff):.3f}", log_coefficient)
                for qx in (2**64, WIDE_CAP):
                    _, _, seeded, seeded_coeff = classical(n, u, c, key_queries=qx)
                    self.assertEqual(f"{ex(seeded):.2f}", selected)
                    self.assertEqual(seeded_coeff, coeff)
                    self.assertGreaterEqual(seeded, chosen)
                    if n == 640 and qx == WIDE_CAP:
                        self.assertGreater(seeded, chosen)

    def test_explicit_composition(self):
        # Compare with an independent expansion of the doubled-bias formula
        # using different hash caps, a nonzero replay term and two selectors.
        with localcontext() as ctx:
            ctx.prec = 180
            ctx.Emin = -40_000_000
            for u in (1, USERS):
                g, h, d, c, t = 4, 9, 7, 3, 2
                M, S = D(2)**128, D(2)**256
                rate = D(2)**D("-138.7" if u == 1 else "-138.352")
                collision = D(u*(u-1)//2)*D(2)**(-15*640**2)
                loss, g_coef, overlap_coef = explicit(640, u, c, g, h, d, t)
                doubled = 56/M + u/S**2 + 6*u/(M*S) + 28*rate + 14/S + 3*collision
                self.assertLess(abs(2*loss/doubled - 1), D("1e-150"))
                unit = 2*u*rate if u == USERS else D(0)
                self.assertEqual(+g_coef, +explicit(640, u, c, g, 0, 0)[1])
                self.assertLess(abs(g_coef - 4*unit), D("1e-180"))
                self.assertLess(abs(overlap_coef - 10*unit), D("1e-180"))

    def test_explicit_limits(self):
        for args in [dict(g=0, h=0, d=0), dict(g=-1), dict(c=0), dict(t=-1)]:
            with self.assertRaises(ValueError):
                explicit(640, **args)
        self.assertEqual(explicit(640, g=0)[1], 0)
        self.assertGreater(explicit(640, d=0)[0], 0)

    def test_linear_costs(self):
        for n, small, large in [
            (640, ("181.35", "266.70"), ("148.03", "246.03")),
            (976, ("275.80", "455.60"), ("275.80", "431.93")),
            (1344, ("366.25", "636.49"), ("366.25", "611.40")),
        ]:
            for cap, expected in [(2**64, small), (WIDE_CAP, large)]:
                reads, old, keys, empirical = table_costs(n, cap)
                self.assertEqual(reads, cap + 2**96 + 2**65)
                self.assertEqual((f"{ex(old):.2f}", f"{ex(keys+empirical):.2f}"), expected)
                self.assertLess(keys+empirical, old)

    def test_read_limits(self):
        # Force the second-moment alternative and saturate the read set.
        reads, old, keys, empirical = table_costs(640, 0, 0, 2**260)
        self.assertEqual(reads, 2**256)
        self.assertEqual(f"{ex(empirical):.3f}", "181.350")
        with localcontext() as ctx:
            ctx.prec = 180
            self.assertEqual(old, keys + empirical)
        reads, _, _, empirical = table_costs(640, 0, 0, 0)
        self.assertEqual((reads, empirical), (0, 0))

    def test_profile_limits(self):
        for opts in [dict(w=0), dict(t=-1), dict(c=0), dict(users=2),
                     dict(key_queries=-1),
                     dict(users=1, key_queries=1)]:
            with self.assertRaises(ValueError):
                classical(976, **opts)


if __name__ == "__main__":
    unittest.main()
