"""Quick rejection tests for the publication checks. No C++ build or file edits."""

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import bounds
from one_shift import check as shift


class PublicationChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = bounds.PAPER.read_text(encoding="utf-8")
        cls.rows = list(bounds.allrows())
        cls.csv = bounds.csv_text(cls.rows)

    def test_originals(self):
        bounds.check_csv(bounds.CSV, self.csv)
        bounds.check_tex(self.source, self.rows)
        bounds.check_lean_rows(self.rows)
        shift.appendix(self.source)

    def test_missing_or_stale_csv(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / bounds.CSV.name
            with self.assertRaises(FileNotFoundError):
                bounds.check_csv(path, self.csv)
            for key in ("2^67", "2^-33", "DLWE_loss_bits", "62.41"):
                with self.subTest(field=key):
                    path.write_text(self.csv.replace(key, "wrong", 1), encoding="utf-8")
                    with self.assertRaises(ValueError):
                        bounds.check_csv(path, self.csv)

    def test_disabled_assertions(self):
        for script in ("bounds.py", "one_shift/check.py"):
            with self.subTest(script=script):
                proc = subprocess.run([sys.executable, "-B", "-O", script, "--help"],
                                      cwd=bounds.BASE, text=True, capture_output=True)
                self.assertNotEqual(proc.returncode, 0)
                self.assertIn("Remove -O", proc.stderr)

    def test_paper_mutations(self):
        # Keep the surrounding tables and formulas intact. Global searches for
        # numbers or matching numerator snippets would miss these edits.
        for old, new in (
            (r"\end{document}", ""),
            (r"\label{tab:loss}", r"\label{tab:other}"),
            (r"\label{eq:quantum}", r"\label{eq:classical}"),
            (r"\newcommand{\qd}{q_{D}}", r"\newcommand{\qd}{q_{F}}"),
            (r"\qg\,\AdvCOR{\Sel}", r"\qf\,\AdvCOR{\Sel}"),
            (r"16 Q^2\,\AdvCOR", r"17 Q^2\,\AdvCOR"),
            (r"8\tau\sqrt{N}/|\Msp|", r"4\tau\sqrt{N}/|\Msp|"),
            (r"$\kappa$ for $t < 2^{26}$", r"$\kappa$ for $t < 2^{27}$"),
            (r"$171$ & $400$", r"$170$ & $400$"),
            (r"$w := 2^{64}$", r"$w := 2^{65}$"),
            (r"$\qx = N + 3w$", r"$\qx = N + 2w$"),
            (r"$\lambda = 2t = 2^{67}$", r"$\lambda = 2t = 2^{66}$"),
            (r"$\lambda = 1$ classically", r"$\lambda = 4$ classically"),
            (r"rounded down to $0.01$ bits", r"rounded up to $0.01$ bits"),
            (r"\textbf{Stat.} & \textbf{DLWE}", r"\textbf{DLWE} & \textbf{Stat.}"),
            (r"\textbf{Computational}", r"\textbf{Statistical}"),
            (r"$2^{-137.35}$", r"$2^{-137.36}$"),
            (r"$114.56$", r"$114.57$"),
            (r"$114.56$", "% $114.56$\n"),
        ):
            with self.subTest(change=old):
                changed = self.source.replace(old, new, 1)
                self.assertNotEqual(changed, self.source)
                with self.assertRaises(ValueError):
                    bounds.check_tex(changed, self.rows)

    def test_worked_examples(self):
        for old, new in (
            (r"2^{67}\AdvCPA{\B_{\rm one}}", r"2^{66}\AdvCPA{\B_{\rm one}}"),
            (r"4\AdvCPA{\B_{\rm amp}}", r"5\AdvCPA{\B_{\rm amp}}"),
            (r"2^{-54.99}", r"2^{-54.98}"),
            (r"2^{-52.58}", r"2^{-52.59}"),
            (r"$512$ for one pass", r"$511$ for one pass"),
            (r"$2736$", r"$2735$"),
            (r"32\qd^2/|\Msp|=32", r"32\qd^2/|\Msp|=31"),
        ):
            with self.subTest(change=old):
                with self.assertRaisesRegex(ValueError, "example"):
                    bounds.check_tex(self.source.replace(old, new), self.rows)

    def test_lean_cells(self):
        for row in self.rows:
            for j in range(3, len(row)):
                with self.subTest(profile=row[0], users=row[1], column=j):
                    altered = list(row)
                    altered[j] = "0.01"
                    with self.assertRaises(ValueError):
                        bounds.check_lean_rows([altered])

    def test_changed_lean_target(self):
        with patch.object(bounds, "PROFILES", bounds.PROFILES.replace("137.35", "137.36")):
            with self.assertRaisesRegex(ValueError, "tab:failure"):
                shift.appendix(self.source)

    def test_certificate_inputs(self):
        for old, new in (("1.045634", "1.045635"), (r"49\cdot 2^{-144}", r"49\cdot 2^{-145}"),
                         ("H=13000", "H=13001"), (r"Peak in units of $2^{-31}$", "Peak")):
            with self.subTest(change=old):
                with self.assertRaises((ValueError, ArithmeticError)):
                    shift.appendix(self.source.replace(old, new, 1))

    def test_certificate_output_and_rounding(self):
        # Synthetic interval strictly within the printed thousandth. The
        # expensive independent computation of the actual interval runs in check.py.
        total = shift.R(2) ** (-shift.R("137.3695"))
        expected = shift.appendix(self.source)[640]
        shift.check_result(expected, 129099522, 123198179, total)
        for old, new in (("123198179", "123198178"), ("137.369", "137.370"), ("137.369", "137.368")):
            with self.subTest(change=old):
                changed = shift.appendix(self.source.replace(old, new, 1))[640]
                with self.assertRaises(ArithmeticError):
                    shift.check_result(changed, 129099522, 123198179, total)
        with self.assertRaises(ArithmeticError):
            shift.check_result(expected, 129099522, 123198179, shift.R(2) ** (-shift.R("137.369 +/- 0.001")))


if __name__ == "__main__":
    unittest.main()
