#!/usr/bin/env python3
"""Exact, independent scalar cross-check of the printed classical exponents.

Use rational bisection, not a floating-point library or the Lean witnesses.
The two brackets certify both the claimed bound and that one more hundredth
of a bit would not follow from these particular rounded failure inputs.
"""
import csv
from fractions import Fraction as Q
from math import comb
from pathlib import Path


PROFILES = {'640': 128, '976': 192, '1344': 256}
BUDGETS = {('1', '1'): (1, 1), ('1', '2^64'): (1, 2**64), ('2^32', '2^64'): (2**32, 2**64)}


def bounds(bits):
    """Enclose 2**(-bits) via integer powers at fixed relative precision."""
    integer = int(bits)
    part = bits - integer
    a, b = part.numerator, part.denominator
    unit = 1 << 28
    lo, hi = 0, unit
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** b * 2**a <= unit ** b:
            lo = mid
        else:
            hi = mid
    return Q(lo, unit << integer), Q(hi, unit << integer)


def check(ell, users, cap, pair):
    failure, x = map(Q, pair)
    m, w = 2**ell, 2**64
    tau = 1 + Q(comb(users * cap, 2), m*m)
    fixed = ((3*w + 3) * tau + comb(users, 2)) / m
    fmin, fmax = bounds(failure)
    if fixed + w*fmax > bounds(x)[0]:
        raise ValueError(f'{ell}, {users}, {cap}: posted bound {x} not certified')
    if fixed + w*fmin <= bounds(x + Q(1, 100))[1]:
        raise ValueError(f'{ell}, {users}, {cap}: check rounding at {x}')


def main():
    expected = {(n, u, c) for n in PROFILES for u, c in BUDGETS}
    source = Path(__file__).resolve().parents[1] / 'MultiTarget' / 'FrodoKEM-bounds.csv'
    with source.open(newline='', encoding='utf-8') as stream:
        for row in csv.DictReader(stream):
            if row['reduction'] != 'classical':
                continue
            key = row['n'], row['u'], row['c']
            if key not in expected:
                raise ValueError(f'Unexpected or duplicate comparison: {key}')
            expected.remove(key)
            users, cap = BUDGETS[key[1:]]
            for column in ('statistical', 'DLWE'):
                failure = row[f'{column}_PK_FAIL_upper']
                if not failure.startswith('2^-'):
                    raise ValueError(f'Invalid failure bound: {failure}')
                check(PROFILES[key[0]], users, cap,
                      (failure.removeprefix('2^-'), row[f'{column}_loss_bits']))
    if expected:
        raise ValueError(f'Missing comparisons: {sorted(expected)}')
    print('Checked 18 classical cells and their hundredth-bit rounding.')


if __name__ == '__main__':
    main()
