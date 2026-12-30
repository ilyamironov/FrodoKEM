#!/usr/bin/env python3
"""Exact counts for Table 4. Run python3 count.py --all or --coefficients.

QuantumTime.lean and Classical.lean give the time coefficients. Storage.lean,
Height.lean and Dense.md specify the quantum registers and tape banks. No circuit
rates or source costs are assumed. The large powers in the report describe
counts, never arrays to be allocated.
"""
import argparse
from dataclasses import dataclass
from math import isqrt
import re

# n -> (bits per matrix entry, plaintext bits)
PROFILES = {640: (15, 128), 976: (16, 192), 1344: (16, 256)}
BUDGET = 1 << 64
CASES = ((1, 1), (1, BUDGET), (1 << 32, BUDGET))
MAX_COUNT = 1 << 256


def checked(value, minimum=0):
    if type(value) is not int or not minimum <= value <= MAX_COUNT:
        raise ValueError(f"expected an integer from {minimum} through 2^256")
    return value


def number(text):
    """Bound both the string and the exponent before conversion."""
    if len(text) <= 78 and re.fullmatch(r"[0-9]+", text):
        return checked(int(text))
    if re.fullmatch(r"2\^[0-9]{1,3}", text) and int(text[2:]) <= 256:
        return 1 << int(text[2:])
    raise ValueError("expected decimal or 2^k with 0 <= k <= 256")


def fmt(x):
    """Compact exact notation for nonnegative counts with large powers of two."""
    if x < 256:
        return str(x)
    shift = (x & -x).bit_length() - 1
    if shift < 8:
        return str(x)
    odd = x >> shift
    return f"2^{shift}" if odd == 1 else f"{odd}*2^{shift}"


@dataclass(frozen=True)
class Banks:
    ell: int
    key_bits: int
    body_bits: int
    row_bits: int  # key row plus encryption row at one noise seed

    @property
    def table_bits(self):
        return self.row_bits << (2 * self.ell)

    @property
    def addresses(self):
        # G1, prekey part of G2, F. The G2 seed database is coherent.
        return (1 << self.key_bits, 1 << (4 * self.ell),
                1 << (self.body_bits + 3 * self.ell))


def banks(n):
    d, ell = PROFILES[n]
    return Banks(ell, 128 + 8*n*d, (8*n + 64)*d, 16*(32*n + 64))


@dataclass(frozen=True)
class Schedule:
    draws: int
    passes: int
    probes: int
    comparisons: int
    rates: dict


def quantum(n, users, cap, transform, decaps, amplified):
    """Worst path including a collision of every salt, so occupancy <= N."""
    slots = checked(users, 1) * checked(cap, 1)
    t = checked(transform) + checked(decaps)
    draws = isqrt(2*t - 1) + 1 if amplified and t else 1
    passes = 2*draws - 1
    probes = 2*t*passes
    comparisons = 2*slots*probes
    pk, derivation, final = banks(n).addresses
    rates = dict(
        publicInput=1, fallback=users, digestEntry=pk,
        derivationEntry=derivation, finalEntry=final, message=2*slots,
        salt=slots, pad=slots, key=slots, leftRight=slots, build=1,
        sampleIndex=int(amplified), finish=1,
        prepare=passes, probePrepare=probes, reference=probes,
        generate=2*probes, compare=2*comparisons, flag=probes,
        decision=passes, hit=draws-1, initial=draws-1)
    return Schedule(draws, passes, probes, comparisons, rates)


def classical(users, cap, reads, decaps):
    """Return the constant, per-source-step and per-tape-address terms.

    Time and space use different price names. Table 4 does not fix the number
    of source steps (including G1 and private draws) or tape cover size.
    """
    slots = checked(users, 1) * checked(cap, 1)
    attempts = checked(reads) * checked(decaps)
    fixed = dict(
        sourceTime=1, setupTime=1, dispatch=1, fallbackTime=users,
        challengeDraw=slots, makeRow=slots+decaps+attempts, leftRight=slots,
        compareRow=slots*(slots + 2*reads)+attempts, lookup=reads+attempts+decaps,
        append=slots+reads+attempts, parse=attempts, encrypt=attempts,
        compareCipher=attempts+decaps*cap,
        sourceSpace=1, setupSpace=1, scratch=1, fallbackSpace=users,
        cipherSpace=slots, rowSpace=slots+reads, messageSpace=reads)
    step = dict(dispatch=1, lookup=1, append=1, draw=1)
    address = dict(tapeCellTime=1, tapeCellSpace=1)
    return fixed, step, address


def coefficients(rates):
    """Group identical coefficients while preserving Lean field names."""
    groups = {}
    for field, value in rates.items():
        groups.setdefault(value, []).append(field)
    for value, fields in groups.items():
        print(f"    {' '.join(fields)} = {fmt(value)}")


def report(n, users, cap, transform, decaps, reads, details):
    b = banks(n)
    fixed, step, address = classical(users, cap, reads, decaps)
    slots = users * cap
    print(f"FrodoKEM-{n}  u={fmt(users)}  c={fmt(cap)}  N={fmt(slots)}")
    print(f"  ROM  G2={fmt(reads)}  d={fmt(decaps)}  calls<={fmt(slots)}"
          f"  re-encryptions<={fmt(fixed['encrypt'])}")
    print(f"  ROM tape bits = {b.ell}*(u + 5*cover)  cover>=2^{4*b.ell}")
    if details:
        for title, rates in (("fixed", fixed), ("per step", step),
                             ("per cover address", address)):
            print(f"  Prices ({title})")
            coefficients(rates)
    print(f"  QROM  Q={fmt(transform)}  d={fmt(decaps)}  t={fmt(transform+decaps)}"
          f"  calls={fmt(slots)}")
    print(f"  Public bits = b(X) + {b.row_bits}*2^{2*b.ell} (T)"
          f" + {b.key_bits}*u + {b.body_bits}*N")
    entries = ' + '.join(map(fmt, b.addresses))
    print(f"  Tape bits = {b.ell}*(u + 6*N + {entries})")
    if details:
        print(f"  Monitor bits = ceil(log2({2*(transform+decaps)+2}*2^{b.ell}*Z"
              f"*(2^{2*b.ell}+1)^(2^{4*b.ell})"
              f"*(Z+2^{4*b.ell}+1+2^{b.ell})^h))")
        print(f"    Z counts source basis labels including lanes."
              f" Record height h <= observations + {fmt(2*decaps)}.")
    for amplified in (False, True):
        plan = quantum(n, users, cap, transform, decaps, amplified)
        print(f"  {'Amplified' if amplified else 'One pass'}  L={plan.draws}"
              f"  index bits={(plan.draws-1).bit_length()}  passes={plan.passes}"
              f"  probes={fmt(plan.probes)}  comparisons<={fmt(plan.comparisons)}")
        if details:
            print("  Front and Rates")
            coefficients(plan.rates)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", type=number, choices=PROFILES)
    for arg in ("users", "cap", "transform", "decaps", "reads"):
        parser.add_argument(f"--{arg}", type=number, metavar="N",
                            help="decimal or 2^k through 2^256")
    parser.add_argument("--all", action="store_true", help="all nine Table 4 rows")
    parser.add_argument("--coefficients", action="store_true",
                        help="show every price coefficient in the Lean bounds")
    args = parser.parse_args()
    custom = (args.profile, args.users, args.cap, args.transform, args.decaps, args.reads)
    if args.all and any(x is not None for x in custom):
        parser.error("--all selects the published parameters and excludes overrides")
    if args.users == 0 or args.cap == 0:
        parser.error("users and cap must be positive")
    rows = ((n, u, c) for n in PROFILES for u, c in CASES) if args.all else [
        (args.profile or 640, args.users or 1, args.cap or 1)]
    q, d, g = (default if x is None else x for x, default in (
        (args.transform, 3*BUDGET), (args.decaps, BUDGET), (args.reads, BUDGET)))
    print("Worst-path counts. Passes include inverses. The compare price includes"
          " uncomputation, doubling candidate comparisons.")
    for n, u, c in rows:
        report(n, u, c, q, d, g, args.coefficients)
    print("b(X) is the setup width. Scratch and program storage are separate"
          " (Dense.md). Set operation prices to obtain total work and storage.")


if __name__ == "__main__":
    main()
