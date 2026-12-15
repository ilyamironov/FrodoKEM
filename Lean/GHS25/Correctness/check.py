"""Recompute all certified endpoints and the 63 baseline entries."""
from decimal import Decimal
from correctness import DATA, USERS, certificate
from lower import EXPONENTS, lower_bound
from selector import PARAMS, WIDE_CAP, WIDE_EXPONENTS, selector, planted, classical_planted
from comparison import PROFILES, CASES, display, losses, print_table


def check():
    if USERS != 2**32 or tuple(DATA) != (640, 976, 1344):
        raise ValueError("Expected the three Frodo profiles and 2^32 users")
    expected = [
        (118032, 118091, 138352),
        (175928, 175980, 199276),
        (227399, 227508, 251141),
    ]
    for n, claims in zip(DATA, expected, strict=True):
        if (DATA[n][-1], EXPONENTS[n], PARAMS[n][-1]) != claims:
            raise ArithmeticError(f"Frodo-{n}: statement changed")
        if DATA[n][:2] != (PROFILES[n][0], int(10*Decimal(PROFILES[n][1]))):
            raise ArithmeticError(f"Frodo-{n}: inconsistent data")
        scale, fresh, seeded = certificate(n)
        unit, lower = lower_bound(n)
        if not (0 < lower*scale <= fresh*unit <= seeded*unit):
            raise ArithmeticError(f"Frodo-{n}: inconsistent bounds")
        den, coefficient = selector(n)
        narrow = planted(n, scale, fresh, coefficient)
        wide = planted(n, scale, fresh, coefficient, WIDE_CAP)
        if WIDE_CAP != 2**96 + 3*2**64 or WIDE_EXPONENTS[n] != (138350 if n == 640 else claims[2]):
            raise ArithmeticError("Unexpected large-budget constants")
        if den != scale or not coefficient <= narrow <= wide:
            raise ArithmeticError("Invalid seeded correction")

        classical = [classical_planted(n, scale, fresh, coefficient, cap)
                     for cap in (2**64, WIDE_CAP)]
        if not (coefficient <= classical[0] <= classical[1] <= wide and classical[0] <= narrow):
            raise ArithmeticError("Invalid classical correction")
        print(f"Frodo-{n}: verified both endpoints, fresh, coherent and classical selector rates "
              "at both budgets", flush=True)
    if CASES != ((1, 1), (1, 2**64), (USERS, 2**64)):
        raise ArithmeticError("Unexpected columns")
    rows = [
        "61.19 61.19 53.03  125.19 125.19 110.93  187.11 187.11 162.40",
        "61.41 61.19 53.03  125.41 125.19 110.93  187.16 187.11 162.40",
        "63.41 63.00 54.03  127.41 127.00 111.93  188.32 188.27 163.40",
        "- - -   28.42 28.42 28.41  60.42 60.42 60.42",
        "- - -   28.42 28.42 -      60.42 60.42 32.08",
        "- - -   55.83 55.83 44.93  119.44 119.44 96.40",
        "- - -   53.41 53.41 44.92  117.33 117.33 96.40",
    ]
    cols = [losses(*case, profile=n) for n in DATA for case in CASES]
    for name, row in zip(cols[0], rows, strict=True):
        if [display(c[name]) for c in cols] != row.replace("-", "vacuous").split():
            raise ArithmeticError(f"Comparison changed for {name}")
    print("All 63 displayed entries match.")
    print_table(64)


if __name__ == "__main__":
    check()
