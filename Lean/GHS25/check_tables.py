"""Reproduce the master tables with Python 3.11+ and no third-party packages.

The table entries are -log2 of additive win-bias losses. A dash means a
loss of at least 1/2. The PKE terms and other LWE gaps remain symbolic.
Run Correctness/check.py separately to recompute the integer certificates.
"""
from decimal import Decimal as D, localcontext
from math import comb

from classical import classical, ex, explicit
from Correctness.comparison import CASES, PROFILES, display, losses
from Correctness.correctness import DATA, USERS
from Correctness.selector import PARAMS, WIDE_CAP
from example import FAIL, TOTAL, terms

W = 2**64
PAGE_ONE = {
    "ROM printed 1+3":      "61.19 61.19 53.03  125.19 125.19 110.93  187.11 187.11 162.40",
    "ROM printed 7+8":      "61.41 61.19 53.03  125.41 125.19 110.93  187.16 187.11 162.40",
    "ROM direct":           "63.41 63.00 54.03  127.41 127.00 111.93  188.32 188.27 163.40",
    "QROM printed 5+6+11":  "- - -   28.42 28.42 28.41   60.42 60.42 60.42",
    "QROM repriced finder": "- - -   28.42 28.42 -       60.42 60.42 32.08",
    "QROM one pass":        "- - -   55.83 55.83 44.93  119.44 119.44 96.40",
    "QROM amplified":       "- - -   53.41 53.41 44.92  117.33 117.33 96.40",
    "ROM selected":         "63.41 63.41 63.41  127.41 127.41 127.41  188.32 188.32 187.07",
    "QROM selected once":   "- - -   55.83 55.83 55.83  119.44 119.44 118.98",
    "QROM selected amp":    "- - -   53.41 53.41 53.41  117.33 117.33 117.21",
    "ROM explicit":         "62.68 62.68 62.68  126.67 126.67 126.67  187.06 187.06 185.77",
}


def rate(n):
    return D(2) ** (-D(PARAMS[n][-1]) / 1000)


def phi(x, n, N, sigma):
    tau = 1 + D(comb(N, 2)) / 2**(2 * PROFILES[n][0])
    return (2 * W * ((2*x).sqrt() + (1 + tau.sqrt()) * sigma))**2


def page_one(n, u, c):
    # Keep the original pre-expansion coin and spread assumptions.
    rows = losses(u, c, W, n)
    rows["ROM selected"] = classical(n, u, c, W)[2]
    rows["ROM explicit"] = explicit(n, u, c, W, W, W)[0]
    change = D(0)
    if u == USERS:
        sigma = D(2) ** (-PROFILES[n][0])
        worst = D(2) ** (-D(DATA[n][-1]) / 1000)
        change = phi(rate(n), n, u*c, sigma) - phi(worst, n, u*c, sigma)
    rows["QROM selected once"] = rows["QROM one pass"] + change
    rows["QROM selected amp"] = rows["QROM amplified"] + change
    return rows


def illustrative(n, cap):
    # The same spread is used for the intercept and the selector coefficient.
    # For D0 >= delta_*, concavity gives a surcharge <= 2u Phi(delta_*) e_sel.
    sigma = (D(2) ** (-PROFILES[n][0]) if cap is not None
             else D(2) ** (-(1 if n == 1344 else 2) * 4 * (n + 8)))
    cq = 2 * USERS * phi(rate(n), n, USERS*W, sigma)
    _, _, base, cc = classical(n, USERS, W, W, key_queries=cap)
    gap = D(2) ** -33
    assert abs(cc / (2*W*USERS*rate(n)) - 1) < D("1e-140")
    total = [base + cc*gap]
    for amp in (False, True):
        v, _, _ = terms(USERS, W, amp, profile=n, w=W, method="selector",
                        seeded=cap is not None, xof_queries=cap)
        assert cq <= 2*USERS*v[FAIL]
        total.append(v[TOTAL] + cq*gap)
    return [f"{-ex(x):.3f}" for x in (cc, cq)] + [show(x) for x in total]


def show(x):
    return "-" if x >= D("0.5") else display(x)


def check():
    assert CASES == ((1, 1), (1, W), (2**32, W)) and USERS == 2**32
    assert WIDE_CAP == USERS*W + 3*W
    columns = [page_one(n, u, c) for n in PROFILES for u, c in CASES]
    print("Page 1, before selector gap. Each profile uses (1,1), (1,2^64), (2^32,2^64).")
    print(" " * 23 + "".join(f"{n:^24}" for n in PROFILES))
    for name, expected in PAGE_ONE.items():
        row = [show(col[name]) for col in columns]
        assert row == expected.split(), (name, row)
        print(f"{name:<23}" + "".join(f"{x:>8}" for x in row))

    print("\nu=2^32, c=w=2^64. First two numbers are log2 of selector coefficients.")
    print("Final three are additive exponents with e_sel <= 2^-33.")
    print("   n     q_XOF     classical coeff   quantum coeff   classical   one pass   amplified")
    for n, expected in [(640, "-41.352 25.648 63.41 - -"),
                        (976, "-102.276 -35.276 127.40 55.83 53.41"),
                        (1344, "-154.141 -87.141 186.10 118.44 117.03")]:
        for cap, label in ((None, "fresh"), (W, "w"), (WIDE_CAP, "N+3w")):
            row = illustrative(n, cap)
            target = expected.split()
            if n == 976 and cap == WIDE_CAP:
                target[-2:] = ["25.42", "23.00"]
            assert row == target, (n, label, row)
            print(f"{n:4} {label:>9} {row[0]:>18} {row[1]:>15}" +
                  "".join(f"{x:>12}" for x in row[2:]))


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec, ctx.Emin = 180, -40_000_000
        check()
