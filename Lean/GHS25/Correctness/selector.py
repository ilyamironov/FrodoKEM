"""Bound the coefficient for public selection, leaving the LWE gap symbolic.

The change of measure uses independent Frodo noise with uniform public matrices.
For the public selector, the key-tag query bound b_K equals q_XOF.
"""
from decimal import Decimal, localcontext
from math import comb, isqrt
if __package__:
    from .correctness import DATA, USERS, L, DEN, WORD, D, up, pow_up, root_up, magnitudes
else:
    from correctness import DATA, USERS, L, DEN, WORD, D, up, pow_up, root_up, magnitudes

# Tilt in millionths, Holder order, smoothing width, shift masses at |1|,|2|
# in millionths before dyadic rounding, frequency cutoff, exponent in 0.001 bits.
PARAMS = {
    640: (1045811, 433, 213, 217564, 231223, 13, 138352),
    976: (1066371, 633, 439, 440048, 71761, 19, 199276),
    1344: (1177980, 64, 2850, 259430, 0, 48, 251141),
}
SHIFT = 1 << 24
# Two reference caps for queries that can access the key-generation tag.
# The larger one uses the counts of the full-budget example in the report.
WIDE_CAP = 2**96 + 3*2**64
WIDE_EXPONENTS = {640: 138350, 976: 199276, 1344: 251141}


def seeded_exponent(n, key_queries):
    """Certified exponent in thousandths of a bit for the stated key cap."""
    if key_queries is None or not 0 <= key_queries <= WIDE_CAP:
        raise ValueError("Selector certificates require q_XOF between 0 and 2^96 + 3*2^64")
    if key_queries <= 2**64:
        return PARAMS[n][-1]
    return WIDE_EXPONENTS[n]


def shifted(counts, width, p, r, j):
    # Shift masses per sign, in units of 1/SHIFT.
    def atom(a):
        return a*SHIFT*max(0, width-j*j)//(2*DEN*width)
    x, y = atom(p), atom(r)
    def w(i):
        return counts[abs(i)] if abs(i) < len(counts) else 0
    return [(SHIFT-2*x-2*y)*w(i) + x*(w(i-1)+w(i+1)) + y*(w(i-2)+w(i+2))
            for i in range(len(counts))]


def selector(n):
    z, alpha, width, p, r, cut, target = PARAMS[n]
    counts = DATA[n][2]
    T = {640:4096, 976:4096, 1344:2048}[n]
    weights = (counts[0],)+tuple(2*w for w in counts[1:])
    partial = 0
    prefactor = root_up(D*USERS, alpha)
    for j, m in magnitudes(counts, z):
        raw = up(sum(w*v for w,v in zip(weights,m,strict=True)),WORD)
        bound = USERS*pow_up(raw, 2*n)
        if j < cut:
            rho = shifted(counts, width, p, r, j)
            moment = 0
            for i, (w, v, h) in enumerate(zip(counts,m,rho,strict=True)):
                # Sum rho*(chi*m/rho)^alpha, with both signs for i>0.
                ratio = up(w*SHIFT*v, h)
                moment += (2 if i else 1)*h*pow_up(ratio, alpha)
            norm = root_up(up(moment,WORD*SHIFT), alpha)
            # root_up returns at least one, so it is a valid upper bound
            # also when the true Holder norm is less than one.
            bound = min(bound, up(prefactor*pow_up(norm, 2*n), D))
        partial += (1 if j in (0,L//2) else 2)*m[1]*bound
    scale = 1 << 352
    top = up(scale*64*(z+DEN)*partial*DEN**T, L*D**2*(z-DEN)*z**T)
    if (top**1000 << target) >= scale**1000:
        raise ArithmeticError(f'Frodo-{n} failed the exponent check')
    return scale, top


def planted(n, scale, fresh, coefficient, key_queries=2**64):
    """Upper bound at zero LWE gap, including both shared-table corrections.

    fresh bounds the expected maximum for fresh tapes in units of 1/scale.
    coefficient bounds the public selector coefficient at the same scale.
    The actual selected rate is bounded by this return value divided by
    scale, times (1 + 2*USERS*e_sel). The final check covers the report caps.
    """
    if key_queries < 0:
        raise ValueError("Negative key-table query count")
    k, a = DATA[n][:2]
    I = R = 1 << (2*k)
    hiding = up(fresh*(comb(USERS, 2) + 4*key_queries**2*USERS), I)
    # Use floor(a/10) for an upper bound on delta_1. Round the root up.
    empirical = isqrt(USERS*scale**2 // (R << (a//10))) + 1
    result = coefficient + empirical + hiding
    if key_queries <= WIDE_CAP and (result**1000 << seeded_exponent(n, key_queries)) >= scale**1000:
        raise ArithmeticError(f"Frodo-{n} failed the planted exponent check")
    return result


def classical_planted(n, scale, fresh, coefficient, key_queries, challenges=2**64, q=2**65):
    """Certify the classical zero-gap rate on the same integer scale.

    The tagged lookup cap is separate from q, the joint public hash cap.
    Use delta_1 <= 2^(-floor(a/10)). For the two stated budgets this
    conservative input still certifies the fresh three-decimal exponent.
    """
    if min(key_queries, challenges, q) < 0:
        raise ValueError("Negative lookup or challenge count")
    k, a = DATA[n][:2]
    I = R = 1 << (2*k)
    L_enc = min(R, key_queries + USERS*challenges + q)
    keys = up(fresh*(comb(USERS, 2) + key_queries*USERS), I)
    denom = R << (a//10)
    linear = up(L_enc*USERS*scale, denom)
    root = isqrt(USERS*scale**2 // denom) + 1
    result = coefficient + keys + min(linear, root)
    if key_queries <= WIDE_CAP and challenges <= 2**64 and q <= 2**65:
        if (result**1000 << PARAMS[n][-1]) >= scale**1000:
            raise ArithmeticError(f"Frodo-{n} failed the classical exponent check")
    return result


if __name__ == '__main__':
    for n in DATA:
        scale, bound = selector(n)
        with localcontext() as ctx:
            ctx.prec = 40
            bits = (Decimal(scale)/bound).ln()/Decimal(2).ln()
            print(f'Frodo-{n}: exponent {bits:.8f}, certified >= {Decimal(PARAMS[n][-1])/1000:.3f}')
