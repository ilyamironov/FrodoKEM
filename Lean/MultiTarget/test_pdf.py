"""Negative controls for the published PDF. All edits are in memory."""
import subprocess
import sys
import unittest
from unittest.mock import patch

import check_pdf
import fitz


class PDFChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.expected = check_pdf.expected_tables()
        cls.pages = {}
        with fitz.open(check_pdf.PDF) as doc:
            for page in doc:
                for number in cls.expected:
                    if page.search_for(f"Table {number}:"):
                        cls.pages[number] = page.number

    def test_published_tables(self):
        with fitz.open(check_pdf.PDF) as doc:
            check_pdf.check(doc, self.expected)

    def test_changed_cells(self):
        # Change the PDF itself, including one case where the plain text is
        # identical but the exponent has been moved down to the baseline.
        for number, old, new in (
            (1, "One pass", "Two passes"),
            (1, "2t", "3t"),
            (1, "171", "170"),
            (3, "Computational", "Statistical"),
            (3, "976", "640"),
            (3, "2−137.35", "0.35"),
            (4, "Quantum, one pass", "Quantum, amplified"),
            (4, "Stat.", "DLWE"),
            (4, "264", "264"),
            (4, "114.56", "114.57"),
            (4, "—", "0"),
        ):
            with self.subTest(table=number, cell=old), fitz.open(check_pdf.PDF) as doc:
                page = doc[self.pages[number]]
                cell = next(line for block in page.get_text("dict")["blocks"]
                            for line in block.get("lines", [])
                            if "".join(s["text"] for s in line["spans"]) == old)
                origin = cell["spans"][0]["origin"]
                page.add_redact_annot(fitz.Rect(cell["bbox"]))
                page.apply_redactions()
                page.insert_text(origin, new, fontsize=9)
                with self.assertRaisesRegex(ValueError, f"Table {number}, row"):
                    check_pdf.check([page], {number: self.expected[number]})

    def test_reordered_rows(self):
        with fitz.open(check_pdf.PDF) as doc:
            rows = check_pdf.read_table(doc, 4)
            rows[2], rows[3] = rows[3], rows[2]
            with patch.object(check_pdf, "read_table", return_value=rows):
                with self.assertRaisesRegex(ValueError, "Table 4, row 3"):
                    check_pdf.check(doc, {4: self.expected[4]})

    def test_disabled_assertions(self):
        proc = subprocess.run([sys.executable, "-B", "-O", check_pdf.__file__, "--help"],
                              text=True, capture_output=True)
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("Remove -O", proc.stderr)


if __name__ == "__main__":
    unittest.main()
