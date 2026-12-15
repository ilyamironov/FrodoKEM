"""Worst-user decryption failure for FrodoPKE. Python 3.11+, standard library.

Run python3 correctness.py. The certificate uses integer arithmetic, including
the roots of unity, all rounding directions and the final fractional-bit tests.
Run Correctness/check.py to check the integer certificates independently of Lean.
"""
from math import comb, isqrt
from time import monotonic

# n -> (message bits, one-user exponent in tenths, Table 3 counts per sign,
#       tilt numerator over 10^6, number of low frequencies, norm cutoff,
#       claimed multi-user exponent in thousandths)
DATA = {
    640: (128, 1387, (9288, 8720, 7216, 5264, 3384, 1918, 958, 422, 164, 56, 17, 4, 1),
          1040546, 11, 16000, 118032),
    976: (192, 1996, (11278, 10277, 7774, 4882, 2545, 1101, 396, 118, 29, 6, 1),
          1060937, 16, 16000, 175928),
    1344: (256, 2525, (18286, 14320, 6876, 2023, 364, 40, 2),
           1165284, 42, 8000, 227399),
}
USERS = 1 << 32
L = 2048
DEN = 10**6
BITS = 112
D = 1 << BITS
WIDTH = (2*BITS + 8)//8
WORD = 1 << 16


def up(a, b):
    """Ceiling for integer arguments with positive denominator."""
    return -((-a)//b)


def pow_up(a, k):
    """Upper bound on (a/D)^k, returned in units of 1/D."""
    v = D
    while k:
        if k & 1:
            v = up(v*a, D)
        k >>= 1
        if k:
            a = up(a*a, D)
    return v


def root_up(a, r):
    """Least b >= D such that (b/D)^r >= a/D."""
    if a <= D:
        return D
    target = a << (BITS*(r-1))
    lo, hi = D, 2*D
    while hi**r < target:
        hi *= 2
    while hi - lo > 1:
        mid = (hi+lo)//2
        if mid**r >= target:
            hi = mid
        else:
            lo = mid
    return hi


def cos_grid(size):
    """Lower and upper endpoints for D*cos(2*pi*j/size) by half angles."""
    if size == 2:
        return [(D, D), (-D, -D)]
    prev = cos_grid(size//2)
    out = []
    for j in range(size):
        a, b = prev[j % len(prev)]
        lo = isqrt(D*(D+a)//2)
        hi = min(D, isqrt(D*(D+b)//2)+1)
        out.append((lo, hi) if j <= size//4 or j >= 3*size//4 else (-hi, -lo))
    return out


def magnitudes(counts, z, size=L):
    """Yield upper bounds for |E[(zeta*omega^j)^(xY)]| for all x >= 0.

    Square the modulus and group the real parts by lag |Y-Y'|.
    Use the lower weight for a negative cosine upper endpoint.
    """
    b = len(counts)-1
    cos_hi = [hi for _, hi in cos_grid(size)]
    rows = []
    for x in range(b+1):
        low = [0]*(2*b+1)
        high = [0]*(2*b+1)
        for y in range(-b, b+1):
            for v in range(-b, b+1):
                e = x*(y+v)
                a, d = (z, DEN) if e >= 0 else (DEN, z)
                num = D * counts[abs(y)] * counts[abs(v)] * a**abs(e)
                den = WORD**2 * d**abs(e)
                low[abs(y-v)] += num//den
                high[abs(y-v)] += up(num, den)
        rows.append(list(zip(low, high)))
    for j in range(size//2+1):
        values = []
        for x, row in enumerate(rows):
            square = 0
            for lag, (a, b) in enumerate(row):
                c = cos_hi[(x*lag*j) % size]
                square += c*(b if c >= 0 else a)
            values.append(isqrt(square)+1)
        yield j, values


def convolve_down(a, b, limit):
    """Kronecker substitution. Each coefficient before division is <= D^2."""
    if sum(a) > D or sum(b) > D:
        raise ArithmeticError("Polynomial mass exceeded one")
    def pack(v):
        return int.from_bytes(b''.join(x.to_bytes(WIDTH, 'little') for x in v), 'little')
    x = pack(a)
    y = x if a is b else pack(b)
    size = len(a)+len(b)-1
    raw = memoryview((x*y).to_bytes(size*WIDTH, 'little'))
    return [int.from_bytes(raw[i:i+WIDTH], 'little') >> BITS
            for i in range(0, min(limit+1, size)*WIDTH, WIDTH)]


def norm_law(n, weights, limit, omitted=0):
    """Coefficientwise lower bound on the law of the squared column norm."""
    p = [0]*((len(weights)-1)**2+1)
    for x, w in enumerate(weights):
        p[x*x] = D*w//WORD
    q = [D]
    k = 2*n - omitted
    while k:
        if k & 1:
            q = convolve_down(q, p, limit)
        k >>= 1
        if k:
            p = convolve_down(p, p, limit)
    return q


def savings(law):
    """Lower bound on total count minus maximum count, at each level v.

    With probability t/D a column reaches this level. For each h, f is a
    lower bound for D*Pr[Bin(8,t/D)<h]. Downward squaring gives a lower
    bound for D*Pr[all USERS counts are below h].
    """
    if USERS < 1 or USERS & (USERS-1):
        raise ValueError("Repeated squaring needs a power of two")
    t = 0
    out = []
    for mass in reversed(law[1:]):
        t += mass
        if not t:
            out.append(0)
            continue
        cdf = 0
        maximum = 0
        for k in range(8):
            cdf += comb(8, k)*t**k*(D-t)**(8-k)
            f = cdf >> (7*BITS)
            for _ in range(USERS.bit_length()-1):
                f = (f*f) >> BITS
                if not f:
                    break
            maximum += D-f
        out.append(max(0, 8*USERS*t-maximum))
    return out  # Descending levels for Horner evaluation.


def expected_sum(n, weights, values, saving):
    """D times an upper bound on E max_i sum_c prod_l m_{x_l}(j)."""
    def union(v):
        one = up(sum(w*m for w, m in zip(weights, v, strict=True)), WORD)
        return 8*USERS*pow_up(one, 2*n)
    raw = union(values)
    if saving is None:
        return raw
    # The term for x=0 is exactly 1. For x>=1 bound m_x by b^(x^2).
    b = max(root_up(m, x*x) for x, m in enumerate(values) if x)
    full = union([pow_up(b, x*x) for x in range(len(weights))])
    rebate = 0
    for y in saving:
        rebate = y + ((b*rebate) >> BITS)
    bound = full - (((b-D)*rebate) >> BITS)
    if bound < 8*D:
        raise ArithmeticError("Invalid expected maximum")
    return min(raw, bound)


def certificate(n):
    k, a, counts, z, cut, limit, target = DATA[n]
    threshold = {640: 4096, 976: 4096, 1344: 2048}[n]
    weights = (counts[0],) + tuple(2*w for w in counts[1:])
    if sum(weights) != WORD:
        raise ArithmeticError("Sampler mass is wrong")
    saved = savings(norm_law(n, weights, limit))
    grid_sum = 0
    for j, m in magnitudes(counts, z):
        factor = 1 if j in (0, L//2) else 2
        num = expected_sum(n, weights, m, saved if j < cut else None)
        grid_sum += factor*m[1]*num
    # Sum both half-lines using the geometric series. Eight rows per column.
    scale = 1 << 352
    fresh = up(scale*8*(z+DEN)*grid_sum*DEN**threshold,
               L*D**2*(z-DEN)*z**threshold)
    # ceil(sqrt(u*delta_1/R)) in units of 1/scale, using floor(a/10).
    correction = isqrt((USERS*scale**2) >> (2*k+a//10)) + 1
    seeded = fresh + correction
    # Integer cross multiplication proves the claimed fractional exponent.
    if (seeded**1000 << target) >= scale**1000:
        raise ArithmeticError(f"Frodo-{n} failed the exponent check")
    return scale, fresh, seeded


if __name__ == "__main__":
    from decimal import Decimal, localcontext
    for n in DATA:
        t0 = monotonic()
        scale, fresh, seeded = certificate(n)
        with localcontext() as ctx:
            ctx.prec = 40
            bits = (Decimal(scale)/seeded).ln()/Decimal(2).ln()
            print(f"Frodo-{n}: exponent {bits:.8f}, certified >= "
                  f"{Decimal(DATA[n][-1])/1000:.3f}, {monotonic()-t0:.2f}s", flush=True)
