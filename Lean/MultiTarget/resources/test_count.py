"""Run python3 -B resources/test_count.py from MultiTarget. Standard library only."""
from collections import Counter
import csv
from pathlib import Path
import subprocess
import sys
import unittest

if __package__:
    from . import count
else:
    import count


class CountTests(unittest.TestCase):
    def test_published_rows(self):
        path = Path(__file__).resolve().parent.parent / "FrodoKEM-bounds.csv"
        with path.open(encoding="utf-8", newline="") as source:
            rows = list(csv.DictReader(source))
        self.assertEqual(len(rows), 27)
        expected = set()
        for n in count.PROFILES:
            for u, c in count.CASES:
                for mode in ("classical", "one pass", "amplified"):
                    expected.add((n, u, c, mode))
        for row in rows:
            n, u, c = map(count.number, (row["n"], row["u"], row["c"]))
            mode = row["reduction"]
            expected.remove((n, u, c, mode))
            self.assertEqual(count.number(row["q_D"]), count.BUDGET)
            if mode == "classical":
                self.assertEqual(count.number(row["q_G2"]), count.BUDGET)
                fixed, _, _ = count.classical(u, c, count.BUDGET, count.BUDGET)
                self.assertEqual(fixed["encrypt"], 2**128)
                continue
            self.assertEqual(row["Q"], "3*2^64")
            amp = mode == "amplified"
            plan = count.quantum(n, u, c, 3*count.BUDGET, count.BUDGET, amp)
            self.assertEqual(plan.draws, int(row["L"] or "1"))
            self.assertEqual(plan.passes, 24_296_003_999 if amp else 1)
            self.assertEqual(plan.comparisons, (2**68)*u*c*plan.passes)
            self.assertEqual(plan.rates["leftRight"], u*c)
        self.assertFalse(expected)

    def test_banks_from_serialized_sizes(self):
        # n, message bytes, public key bytes, body bytes without salt,
        # combined number of 16-bit words from the key and encryption rows.
        for n, msg, key, body, words in ((640, 16, 9616, 9720, 20544),
                                          (976, 24, 15632, 15744, 31296),
                                          (1344, 32, 21520, 21632, 43072)):
            b = count.banks(n)
            self.assertEqual((b.ell, b.key_bits, b.body_bits), (8*msg, 8*key, 8*body))
            self.assertEqual(b.table_bits, 16*words*256**(2*msg))
            self.assertEqual(b.addresses, (256**key, 256**(4*msg), 256**(body+3*msg)))

    def test_expanded_quantum_trace(self):
        # Enumerate a tiny worst path instead of using the closed cost formula.
        for amp in (False, True):
            plan = count.quantum(640, 2, 3, 3, 1, amp)
            totals = Counter(publicInput=1, fallback=2, build=1, finish=1,
                             sampleIndex=int(amp), digestEntry=2**76928,
                             derivationEntry=2**512, finalEntry=2**78144)
            for _ in range(6):
                totals.update("message message salt pad key leftRight".split())
            trace = ["monitor"]
            if amp:  # ceil(sqrt(8)) = 3, maximal iteration index 2
                trace.extend(["hit", "inverse", "initial", "monitor"] * 2)
            for op in trace:
                if op in ("hit", "initial"):
                    totals[op] += 1
                    continue
                totals.update(["prepare", "decision"])
                for _ in ("forward", "reverse"):
                    for _ in range(4):
                        totals.update(["probePrepare", "reference", "flag"])
                        for _ in ("compute", "uncompute"):
                            totals["generate"] += 1
                            totals["compare"] += 12
            self.assertEqual(Counter(plan.rates), totals)
            self.assertEqual(totals["compare"], 2*plan.comparisons)

    def test_classical_actions_and_logs(self):
        fixed, step, address = count.classical(2, 3, 4, 5)
        totals = Counter(sourceTime=1, setupTime=1, dispatch=1, fallbackTime=2,
                         sourceSpace=1, setupSpace=1, scratch=1, fallbackSpace=2,
                         cipherSpace=6, rowSpace=10, messageSpace=4)
        for _ in range(6):
            totals.update("challengeDraw makeRow append leftRight".split())
            totals["compareRow"] += 10
        for _ in range(4):
            totals.update(["lookup", "append"])
            totals["compareRow"] += 6
        for _ in range(5):
            totals.update(["makeRow", "lookup"])
            totals["compareCipher"] += 3
            for _ in range(4):
                totals.update("parse lookup encrypt compareCipher append makeRow compareRow".split())
        self.assertEqual(fixed, totals)
        self.assertEqual(step, Counter("dispatch lookup append draw".split()))
        self.assertEqual(address, {"tapeCellTime": 1, "tapeCellSpace": 1})

    def test_rounding_and_zero(self):
        for t in (0, 1, 2, 3, 8, 9, 2**127-1, 2**127, 2**127+1):
            plan = count.quantum(976, 1, 1, t, 0, True)
            self.assertGreaterEqual(plan.draws**2, 2*t)
            if t:
                self.assertLess((plan.draws-1)**2, 2*t)
            else:
                self.assertEqual((plan.draws, plan.passes, plan.probes), (1, 1, 0))
                self.assertEqual(plan.rates["compare"], 0)
                self.assertEqual(plan.rates["sampleIndex"], 1)
        fixed, _, _ = count.classical(1, 1, 0, 5)
        self.assertEqual(fixed["encrypt"], 0)
        self.assertEqual(fixed["compareCipher"], 5)

    def test_input_limits_and_report(self):
        for bad in ("-1", "2^-1", "2^257", "2^10000000", "0"*100, str(2**256 + 1)):
            with self.assertRaises(ValueError):
                count.number(bad)
        for bad in (0, -1, 2**256 + 1):
            with self.assertRaises(ValueError):
                count.quantum(640, bad, 1, 1, 1, True)
        command = [sys.executable, "-B", count.__file__]
        text = subprocess.check_output(command + ["--all", "--coefficients"], text=True)
        self.assertEqual(text.count("FrodoKEM-"), 9)
        self.assertIn("comparisons<=24296003999*2^164", text)
        self.assertIn("128*(u + 6*N + 2^76928 + 2^512 + 2^78144)", text)
        self.assertIn("compare = 24296003999*2^165", text)
        for ell in (128, 192, 256):
            line = f"ROM tape bits = {ell}*(u + 5*cover)  cover>=2^{4*ell}"
            self.assertEqual(text.count(line), 3)
        zero = subprocess.check_output(command + ["--transform", "0", "--decaps", "0"],
                                       text=True)
        self.assertIn("Amplified  L=1  index bits=0  passes=1  probes=0", zero)


if __name__ == "__main__":
    unittest.main()
