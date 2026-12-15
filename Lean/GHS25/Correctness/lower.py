"""Independent check on sharpness. Prove lower bounds on worst-key risk.

All real intervals enclose their endpoints at scale D. Complex intervals are
rectangles. Reporting decimal logarithms is separate from the integer tests.
"""
from decimal import Decimal, localcontext
from math import isqrt, comb
from time import monotonic
from correctness import (DATA, USERS, D, BITS, WORD, DEN, L, cos_grid, magnitudes,
                         norm_law, root_up, up, pow_up)

# The inversion length here is 4096. Use the upper-bound grid at twice the
# angular resolution. Absolute upper estimates do not need phase information.
SIZE = 4096
N = 8*USERS
EXPONENTS = {640: 118091, 976: 175980, 1344: 227508}
ONE = ((D, D), (0, 0))
ZERO = ((0, 0), (0, 0))


def frac(a, b):
    return (a*D//b, up(a*D, b))


def add(x, y):
    return (x[0]+y[0], x[1]+y[1])


def neg(x):
    return (-x[1], -x[0])


def mul(x, y):
    p = (x[0]*y[0], x[0]*y[1], x[1]*y[0], x[1]*y[1])
    return (min(p)//D, up(max(p), D))


def div(x, y):
    if y[0] <= 0:
        raise ArithmeticError("Nonpositive interval denominator")
    return mul(x, (D*D//y[1], up(D*D, y[0])))


def prod(x, y):
    a, b = x
    c, d = y
    return add(mul(a, c), neg(mul(b, d))), add(mul(a, d), mul(b, c))


def power(x, k):
    y = ONE
    while k:
        if k & 1:
            y = prod(y, x)
        x = prod(x, x)
        k >>= 1
    return y


def modulus(z):
    return isqrt(max(a*a for a in z[0])+max(a*a for a in z[1]))+1


def prepare(counts, z):
    grid = cos_grid(SIZE)
    roots = [(a, grid[(SIZE//4-j) % SIZE]) for j, a in enumerate(grid)]
    w = []
    for x in range(len(counts)):
        row = []
        for y in range(1-len(counts), len(counts)):
            a, b = (z, DEN) if x*y >= 0 else (DEN, z)
            row.append((x*y, frac(counts[abs(y)]*a**abs(x*y), WORD*b**abs(x*y))))
        w.append(row)
    return roots, w


def factors(j, roots, weights):
    out = []
    for row in weights:
        a = b = (0, 0)
        for xy, c in row:
            re, im = roots[(j*xy) % SIZE]
            a, b = add(a, mul(re, c)), add(b, mul(im, c))
        out.append((a, b))
    return out


def multiplier(j, z, T, roots):
    # omega^(-jT)*(z+omega^(-j))/(z-omega^(-j)), z in units of DEN
    x, y = roots[-j]
    den = add(frac(z*z+DEN**2, DEN**2), neg(mul(frac(2*z, DEN), x)))
    ratio = div(frac(z*z-DEN**2, DEN**2), den), div(mul(frac(2*z, DEN), y), den)
    return prod(roots[(-j*T) % SIZE], ratio)


def selected_weights(n, weights, cap, first):
    # Retain a unique winning column with a slightly reduced dyadic weight.
    if N < 1 or N & (N-1):
        raise ValueError("Repeated squaring needs a power of two")
    full = norm_law(n, weights, cap)
    minus = norm_law(n, weights, cap, omitted=1)
    residual = D-sum(minus)
    if residual < 0:
        raise ArithmeticError("Invalid residual mass")
    if first < (len(weights)-1)**2:
        raise ValueError('Level too small for the coordinate count formula')
    cdf = sum(full[:first])
    laws = []
    for v in range(first, cap+1):
        # The stricter condition for N columns implies a lower bound for N-1.
        p = cdf
        for _ in range(N.bit_length()-1):
            p = p*p//D
        cdf += full[v]
        mass = (N*p*full[v])//D
        counts = [up(N*p*(2*n)*w*(minus[v-x*x]+residual), D*WORD)
                  for x, w in enumerate(weights)]
        laws.append((mass, counts))
    return laws


def low_contribution(j, T, z, roots, wt, selected, first):
    f = factors(j, roots, wt)
    a = f[1]
    b = max(root_up(modulus(g), x*x) for x, g in enumerate(f) if x)
    err = [0, 0]
    for x in range(2, len(f)):
        ref = power(a, x*x)
        err.append(modulus((add(f[x][0], neg(ref[0])), add(f[x][1], neg(ref[1])))))
    # Horner for sum P_v f_1^v. The norm error uses b^(v+1) conservatively.
    main, loss = ZERO, 0
    for mass, c in reversed(selected):
        ar, ai = prod(main, a)
        main = add(ar, (mass, mass)), ai
        loss = up(loss*b + sum(e*r for e, r in zip(err, c, strict=True)), D)
    main = prod(main, power(a, first+1))
    main = prod(main, multiplier(j, z, T, roots))[0][0]
    loss = up(loss*pow_up(b, first+1)*(z+DEN), D*(z-DEN))
    return main, loss


def moment_bound(n, weights, z, r):
    # Return the one-column MGF of one entry including E'', or the product
    # for two independent rows at the same column, scaled by D.
    m = next(magnitudes(DATA[n][2], z))[1]
    one = up(sum(w*v**r for w, v in zip(weights, m, strict=True)), WORD*D**(r-1))
    return up(m[1]**r*pow_up(one, 2*n), D**r)


def lower_bound(n):
    k, _, counts, z, cut, cap, target = DATA[n]
    weights = (counts[0],)+tuple(2*w for w in counts[1:])
    T = {640:4096, 976:4096, 1344:2048}[n]
    first = {640:12300, 976:12200, 1344:6250}[n]
    # A small set of levels suffices. The remainder must be bounded using
    # the full capped law, so do not truncate the polynomial to this window.
    last = {640:14700, 976:14400, 1344:7400}[n]
    if SIZE != 2*L or T + SIZE >= (1 << (15 if n == 640 else 16))-T:
        raise ArithmeticError("Check the alias-free decoding interval")
    selected = selected_weights(n, weights, cap, first)[:last-first+1]
    roots, wt = prepare(counts, z)
    total = error = 0
    for j in range(2*cut):
        main, loss = low_contribution(j, T, z, roots, wt, selected, first)
        factor = 2 if j else 1
        total += factor*main
        error += factor*loss
    high = 0
    for j, m in magnitudes(counts, z, size=SIZE):
        if j < 2*cut:
            continue
        avg = up(sum(x*y for x,y in zip(weights,m,strict=True)), WORD)
        high += (1 if j == SIZE//2 else 2)*N*m[1]*pow_up(avg, 2*n)
    high = up(high*(z+DEN), D*(z-DEN))
    scale = 1 << 384
    core = scale*(total-error-high)*DEN**T//(D*SIZE*z**T)
    core = core*(z**SIZE-DEN**SIZE)//z**SIZE
    # Geometric aliases below the threshold, then above threshold+SIZE.
    zp = {640:1075000, 976:1110000, 1344:1240000}[n]
    if zp <= z:
        raise ArithmeticError("Second tilt must be larger")
    left = up(2*scale*DEN**SIZE, z**SIZE)
    right = up(2*scale*N*moment_bound(n, weights, zp, 1)*DEN**T*z**SIZE,
               D*zp**(T+SIZE))
    # For a pair of failing rows, both have absolute noise >= T.
    pair = up(4*scale*N*moment_bound(n, weights, z, 2)*DEN**(2*T), D*z**(2*T))
    floor = 8*(core-left-right)-28*pair
    if floor <= 0:
        raise ArithmeticError(f"No lower bound for {n}: {core}, {left}, {right}, {pair}")
    # Distinct key labels suffice. Jensen over the encryption table gives
    # at least the fresh maximum in conditional expectation in that case.
    keys = 1 << 128
    num = floor*(keys-comb(USERS,2))
    if (num**1000 << EXPONENTS[n]) <= (scale*keys)**1000:
        raise ArithmeticError(f"Frodo-{n} did not certify the lower endpoint")
    return scale, floor


if __name__ == '__main__':
    for n in DATA:
        start = monotonic()
        scale, lower = lower_bound(n)
        with localcontext() as ctx:
            ctx.prec = 40
            bits = (Decimal(scale)/lower).ln()/Decimal(2).ln()
            print(f'Frodo-{n}: fresh lower-bound exponent {bits:.8f}, certified <= {Decimal(EXPONENTS[n])/1000:.3f}, {monotonic()-start:.2f}s', flush=True)
