"""Evaluate the finite premises of ShiftComparison.lean (Python 3.10+, python-flint).

Run `python3 check.py [640 976 1344]` from a checkout. The C++17 helper is
compiled into a temporary directory. This is independent numerical evidence,
not a Lean term proving Inputs. No floating-point comparisons are used.
"""

if not __debug__:
    raise SystemExit("Checks require Python assertions. Remove -O and unset PYTHONOPTIMIZE.")

import argparse
import re
import subprocess
import sys
from fractions import Fraction as F
from math import ceil, comb
from pathlib import Path
from tempfile import TemporaryDirectory

from flint import arb as R, ctx

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
import bounds
from bounds import LEVELS, PROFILES, lean_row as row

CORRECTNESS = ROOT.parent / "FrodoSecurity/SecurityProofs/Correctness"
SAMPLER = (CORRECTNESS / "Spreadness.lean").read_text(encoding="utf-8")
FAILURE = (CORRECTNESS / "FailureBounds.lean").read_text(encoding="utf-8")
U = 2**32
Q = 2**31  # Integer grid scale, independent of the paper's query count Q.


def require(ok, name):
    if not ok:
        raise ArithmeticError(f"failed or inconclusive: {name}")


def parameters(n):
    return tuple(map(int, row(PROFILES, "params", n).removeprefix("⟨").removesuffix("⟩").split(",")))


def tex_ceiling(name, n):
    num, exp = row(PROFILES, name, n).split(" / 2^")
    return ("" if num == "1" else num + r"\cdot") + "2^{-" + exp + "}"


def appendix(source):
    """Match all three printed input rows to Lean. Return the expected DP outputs."""
    body = bounds.document(source)
    bounds.check_failure_table(body)
    _, app = body.split(r"\label{app:one-shift}")
    for item in (r"$u=2^{32}$", r"$H=13000$", r"$H=7500$", r"$-800\le d\le8500$",
                 r"$2^{-31}$", r"\le (31/32)\,2^{-113}."):
        bounds.expect(app, item, "one-shift certificate")
    inputs, results = bounds.environments(app, "tabular")
    ceilings, = bounds.environments(app, "array")
    params = [r"""\toprule
        $n$ & $z$ & $\alpha$ & $(s_1,s_2,s_5)$ & $(k_1,k_2,k_3)$ & $2^{31}C$ \\
        \midrule"""]
    limits = [r"n & \eta_0\text{ ceiling} & d\text{ ceiling} & \LT\text{ ceiling}\\\hline"]
    for n in LEVELS:
        num, alpha, s1, s2, s5, k1, k2, k3, c_num = parameters(n)
        z = f"{num//10**6}.{num%10**6:06d}"
        params.append(rf"{n}&{z}&{alpha}&$({s1},{s2},{s5})$&$({k1},{k2},{k3})$&{c_num}\\")
        limits.append("&".join([str(n)] + [tex_ceiling(name, n) for name in
                                           ("etaCeil", "dCeil", "transferCeil")]))
    require(inputs == "{rrrrrr}" + bounds.compact("".join(params)) + r"\bottomrule",
            "Appendix A parameters and units")
    require(ceilings == "{c|ccc}" + bounds.compact(limits[0]) + r"\\".join(limits[1:]),
            "Appendix A ceilings")
    header = bounds.compact(r"""{@{}rrrr@{}}\toprule
        $n$ & Peak in units of $2^{-31}$ & Stopping bound in the same units & Exponent \\
        \midrule""")
    require(results.startswith(header) and results.endswith(r"\bottomrule"), "Appendix A output units")
    rows = results.removeprefix(header).removesuffix(r"\bottomrule").split(r"\\")
    require(len(rows) == len(LEVELS) + 1 and not rows[-1], "Appendix A row count")
    expected = {}
    for n, line in zip(LEVELS, rows):
        profile, peak, stop, exponent = line.split("&")
        require(profile == str(n) and re.fullmatch(r"\d+\.\d{3}", exponent), "Appendix A row")
        expected[n] = (int(peak), int(stop), exponent)
    return expected


def check_result(expected, peak, stop, total):
    printed_peak, printed_stop, exponent = expected
    require((peak, stop) == (printed_peak, printed_stop), "Appendix A peak and stopping bound")
    # Reject ambiguous Arb intervals as well as wrong rounding in either direction.
    x = -total.log() / R(2).log()
    require(R(exponent) <= x and x < R(exponent) + R(1)/1000, "Appendix A exponent")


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
    return peak, stop


def check(exe, n, expected):
    counts = tuple(
        map(int, row(SAMPLER, "halfWeights", n).removeprefix("[").removesuffix("]").split(","))
    )
    require(counts == bounds.DATA[n][2], "same sampler weights in both calculations")
    require(int(row(FAILURE, "failureTenths", n)) == bounds.DATA[n][1], "single-user input")
    params = parameters(n)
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
    peak, stop = envelope(exe, n, k, z, a, ys, chi, moment, M, c_num)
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
    goal = bounds.shift_target(n)
    # Price the printed budgets independently, using the ceiling on the fresh
    # maximum from ShiftTransfer.lean. The 640 second moment was checked above.
    ell, d = bounds.DATA[n][:2]
    one = bounds.exp_bound(100*d)
    fresh_max = F(31, 32 * 2**113) if n == 640 else U*one
    cap = bounds.xof_cap(U * bounds.W)
    require(U == bounds.USERS and cap == 2**96 + 3*2**64, "users and key-domain budget")
    for coherent in (False, True):
        cost = bounds.correction(U, 2**(2*ell), cap, one, fresh_max, coherent)
        require(cost <= ceiling("transferCeil", n), "shared table transfer")
    total = transfer + rare + coeff * R(2) ** gamma
    require(total < R(2) ** (-R(goal)), "selector bound")
    check_result(expected, peak, stop, total)
    print(f"  -log2 total with transfer ceiling={bits(total)}; target={goal}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("levels", nargs="*", type=int)
    args = parser.parse_args()
    if not set(args.levels) <= set(LEVELS):
        parser.error("expected 640, 976 or 1344")
    ctx.prec = 256
    expected = appendix(bounds.PAPER.read_text(encoding="utf-8"))
    print("One-shift numerical premises at u=2^32, b_key<=2^96+3*2^64, assuming gap<=2^-33.",
          flush=True)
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
            check(exe, n, expected[n])
    print("Checked requested profiles against the failure table and Appendix A. "
          "External numerical evidence only. The gap is assumed.")


if __name__ == "__main__":
    main()
