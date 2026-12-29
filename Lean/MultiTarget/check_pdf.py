"""Check Tables 1, 3 and 4 in a typeset paper using PyMuPDF.

Run python3 -B check_pdf.py [PDF]. The references are the numerical inputs
and rows used by bounds.py, checked against the published CSV. This checks
the PDF text and its layout in the tables, not the captions, prose or proofs.
"""
import argparse
from pathlib import Path

if not __debug__:
    raise SystemExit("Checks require Python assertions. Remove -O and unset PYTHONOPTIMIZE.")

import fitz
import bounds

PDF = bounds.PAPER.with_suffix(".pdf")


def power(n):
    if n < 1 or n & (n - 1):
        raise ValueError(f"expected a power of two, got {n}")
    return "1" if n == 1 else f"2^{n.bit_length() - 1}"


def expected_tables():
    # Keep the display conversion independent of the TeX row generators.
    rows = list(bounds.allrows())
    bounds.check_csv(bounds.CSV, bounds.csv_text(rows))
    threshold = power(bounds.THRESHOLD)
    modes = [
        ["Reduction mode", "CPA multiplier λ", f"κ for t ≥ {threshold}", f"κ for t < {threshold}"],
        ["One pass", "2t", str(bounds.KAPPA[0]), str(bounds.SMALL_KAPPA[0])],
        ["Amplification", "4", str(bounds.KAPPA[1]), str(bounds.SMALL_KAPPA[1])],
    ]
    failure = [["n", "D", "B", "ℓ", "Single user", "Statistical", "Computational"]]
    for n in bounds.LEVELS:
        ell, d, *_, stat = bounds.DATA[n]
        failure.append([str(n), "15" if n == 640 else "16", str(ell // 64), str(ell),
                        f"2^−{d / 10:.1f}", f"2^−{stat / 1000:.3f}", f"2^−{bounds.shift_target(n)}"])
    loss = [
        ["Classical (ROM)", "Quantum, one pass", "Quantum, amplified"],
        ["n", "n_u", "n_c"] + ["Stat.", "DLWE"] * 3,
    ]
    for n, u, c, *values in rows:
        loss.append([str(n), power(u), power(c)] + ["—" if v == "vacuous" else v for v in values])
    return {1: modes, 3: failure, 4: loss}


def cell_text(spans):
    # Use baseline offsets to distinguish, for example, 2^64 from 264.
    baseline = spans[0]["origin"][1]
    text = ""
    previous = ""
    for span in spans:
        offset = span["origin"][1] - baseline
        script = "^" if offset < -1 else "_" if offset > 1 else ""
        if script != previous:
            if previous:
                raise ValueError("unexpected text following a superscript or subscript")
            text += script
            previous = script
        text += span["text"]
    # PDF extractors can omit the thin space after a relation symbol.
    return " ".join(text.replace("≥", " ≥ ").replace("<", " < ").split())


def read_table(doc, number):
    # Locate the booktabs rules immediately above the numbered caption.
    # This works when an edit moves the table to a different page.
    matches = [(page, hit) for page in doc for hit in page.search_for(f"Table {number}:")]
    if len(matches) != 1:
        raise ValueError(f"Table {number}: expected one caption, found {len(matches)}")
    page, caption = matches[0]
    rules = sorted(d["rect"].y0 for d in page.get_drawings()
                   if d["rect"].width > 150 and d["rect"].height < 1
                   and (d["width"] or 0) > 0.65 and d["rect"].y0 < caption.y0)
    if len(rules) < 2:
        raise ValueError(f"Table {number}: missing top or bottom rule")
    top, bottom = rules[-2:]
    # In this layout PyMuPDF returns one text line per cell. Sort by
    # coordinates, since PDF content stream order need not be reading order.
    cells = []
    for block in page.get_text("dict")["blocks"]:
        for line in block.get("lines", []):
            spans = line["spans"]
            x, y = spans[0]["origin"]
            if top < y < bottom:
                cells.append((y, x, cell_text(spans)))
    rows = []
    for y, x, text in sorted(cells):
        if not rows or y - baseline > 0.5:
            rows.append([])
            baseline = y
        rows[-1].append((x, text))
    return [[text for x, text in sorted(row)] for row in rows]


def check(doc, expected):
    for number, table in expected.items():
        actual = read_table(doc, number)
        if len(actual) != len(table):
            raise ValueError(f"Table {number}: expected {len(table)} rows, found {len(actual)}")
        for i, (got, want) in enumerate(zip(actual, table), 1):
            if got != want:
                raise ValueError(f"Table {number}, row {i}: expected {want}, found {got}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pdf", nargs="?", type=Path, default=PDF)
    args = parser.parse_args()
    with fitz.open(args.pdf) as document:
        check(document, expected_tables())
    print(f"{args.pdf.name}: Tables 1, 3 and 4 match the coefficients, profiles and CSV.")
