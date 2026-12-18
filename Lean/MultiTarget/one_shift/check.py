"""Evaluate the finite premises of ShiftComparison.lean (Python 3.10+, python-flint).

Run `python3 check.py [640 976 1344]` from a checkout. The C++17 helper is
compiled into a temporary directory. This is independent numerical evidence,
not a Lean term proving Inputs. No floating-point comparisons are used.
"""

import argparse
import re
import subprocess
from fractions import Fraction as F
from math import ceil, comb
from pathlib import Path
from tempfile import TemporaryDirectory

from flint import arb as R, ctx

ROOT = Path(__file__).resolve().parent.parent
PROFILES = (ROOT / "lean/ShiftProfiles.lean").read_text(encoding="utf-8")
SAMPLER = (ROOT.parent / "FrodoSecurity/SecurityProofs/Correctness/Spreadness.lean").read_text(
    encoding="utf-8"
)
U = 2**32
Q = 2**31
LEVELS = (640, 976, 1344)


def require(ok, name):
    if not ok:
        raise ArithmeticError(f"failed or inconclusive: {name}")


def row(source, definition, n):
    """Read just the literal data in the named Lean definition, fail on format changes."""
    body = source.split(f"def {definition} ", 1)[1].split("\n\n", 1)[0]
    (value,) = re.findall(rf"^ *\| \.l{n} +=> (.+)$", body, re.M)
    return value


def ceiling(name, n):
    num, exp = row(PROFILES, name, n).split(" / 2^")
    return F(int(num), 2 ** int(exp))


def real(x):
    return R(x.numerator) / x.denominator


def bits(x):
    return (-x.log() / R(2).log()).str(13)


def envelope(exe, n, k, z, a, ys, chi, moment, M, c_num):
    """DP.Valid: exact endpoints, rounded transition probabilities and finite rows."""
    B = max(ys)
    H = 7500 if n == 1344 else 13000
    left, right = 800, 8500
    ratio, growth = F(101, 100), F(1004, 1000)
    require(3 <= B <= 12 and z > 1 and ratio >= 1 and growth >= 1, "parameters")
    require(1 + k[0] + 4 * k[1] + 9 * k[2] + B * B < H, "seed horizon")
    require(2 * Q <= z**left, "left_test")
    require(2 * Q * growth**H <= ratio**right, "right_test")
    data = [B, a, H, left, right, *k]
    for i in range(1, B + 1):
        require(M[i] >= 1, "lower")
        require(moment(i, z * ratio) <= M[i] * growth ** (i * i), "upper")
        # Off the support, both the true and stored weights are zero.
        data.extend(ceil(Q * chi(y) * z ** (i * y) / M[i]) for y in ys)
    # The threshold tie counts once, not twice.
    data.extend(ceil(2 * Q / z**r) for r in range(left, 0, -1))
    data.extend([Q] + [0] * right)
    out = subprocess.run(
        [str(exe)],
        input=" ".join(map(str, data)) + "\n",
        text=True,
        stdout=subprocess.PIPE,
        check=True,
    )
    peak, stop = map(int, out.stdout.split())
    require(1 <= c_num and 0 < peak <= c_num and 0 < stop <= c_num, "unit_le, peak, stop")
    print(f"{n}: peak={peak}, stop={stop}, ceiling={c_num} (units of 2^-31)")


def check(exe, n):
    counts = tuple(
        map(int, row(SAMPLER, "halfWeights", n).removeprefix("[").removesuffix("]").split(","))
    )
    params = tuple(
        map(int, row(PROFILES, "params", n).removeprefix("⟨").removesuffix("⟩").split(","))
    )
    num, alpha, s1, s2, s5, k1, k2, k3, c_num = params
    shift = (s1, s2, s5)
    k = (k1, k2, k3)
    N, B = 2 * n, len(counts) - 1
    a = 2048 if n == 1344 else 4096
    z = F(num, 10**6)
    ys = range(-B, B + 1)
    require(min(counts) > 0 and min(params) >= 0 and alpha > 1, "positive masses and order")
    require(sum(k) <= N and 2 * sum(shift) < 65536, "seed counts and shift law")

    def chi(y):
        return F(counts[abs(y)], 65536) if abs(y) <= B else F(0)

    def rho(x):
        # Only x in the support of chi contributes to J. B + 5 is far below q/2.
        delta = sum(w * (chi(x - i) + chi(x + i)) for w, i in zip(shift, (1, 2, 5)))
        return ((65536 - 2 * sum(shift)) * chi(x) + delta) / 65536

    def moment(x, t):
        return sum(chi(y) * t ** (x * y) for y in ys)

    require(sum(map(chi, ys)) == 1, "sampler normalization")
    M = [moment(i, z) for i in range(B + 1)]
    envelope(exe, n, k, z, a, ys, chi, moment, M, c_num)
    C = R(c_num) / Q  # Use the Lean ceiling even if the computed peak is smaller.
    scale = 64 * real(M[1]) / real(z) ** a
    Z = sum(real(chi(x) * M[abs(x)]) for x in ys)
    beta = R(0)
    for i, minimum in enumerate(k, 1):
        p = 2 * real(chi(i) * M[i]) / Z
        beta += sum(comb(N, j) * p**j * (1 - p) ** (N - j) for j in range(minimum))
    rare = scale * 2 * U * Z**N * beta
    J = sum(real(rho(x)) * real(chi(x) * M[abs(x)] / rho(x)) ** alpha for x in ys)
    coeff = scale * C * (U * J**N).root(alpha)
    require(rare <= real(ceiling("etaCeil", n)), "Inputs.rare")
    require(coeff <= real(ceiling("dCeil", n)), "Inputs.moment")
    print(f"  -log2 rare={bits(rare)}, coefficient={bits(coeff)}")
    if n == 640:
        A2 = sum(real(chi(x) * M[abs(x)] ** 2) for x in ys)
        fresh = rare + scale * C * (U * A2**N).sqrt()
        require(fresh <= real(F(31, 32 * 2**113)), "SecondCheck")
        print(f"  -log2 fresh maximum={bits(fresh)}")
    # The transfer ceiling and final arithmetic are also proved in Lean.
    gamma = 1 - R(1) / alpha
    transfer = real(ceiling("transferCeil", n))
    goal = row(PROFILES, "targetBits", n)
    total = transfer + rare + coeff * R(2) ** gamma
    require(total < R(2) ** (-R(goal)), "selector bound")
    print(f"  -log2 total with transfer ceiling={bits(total)}; target={goal}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("levels", nargs="*", type=int)
    args = parser.parse_args()
    if not set(args.levels) <= set(LEVELS):
        parser.error("expected 640, 976 or 1344")
    ctx.prec = 256
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "envelope"
        subprocess.run(
            [
                "c++",
                "-std=c++17",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                str(ROOT / "one_shift/envelope.cpp"),
                "-o",
                str(exe),
            ],
            check=True,
        )
        for n in args.levels or LEVELS:
            check(exe, n)


if __name__ == "__main__":
    main()
