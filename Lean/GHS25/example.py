"""End-to-end GHS25 additive costs in absolute win bias.

No LWE gap is estimated. The selector option returns the intercept of a
linear bound with an extra coefficient times e_sel. For a shared ideal
expansion table, q_XOF counts adversarial lookups in the entire table.
The public hashes G and H and decapsulation each have their own cap w.
One monitor runs the simulation forward and backward. Each traversal
uses two cache lookups per G call, plus the adversary's direct lookups.
"""
from argparse import ArgumentParser
from decimal import Decimal as Real, localcontext
from math import comb, isqrt
from Correctness.correctness import DATA, USERS
from Correctness.selector import PARAMS, seeded_exponent

two = Real(2)
TOTAL = "Total excluding LWE"
FAIL = "Correctness and spread"


def bits(x):
    return "infinite" if x == 0 else f"{-x.ln() / two.ln():.2f}"


def budgets(g, xof_queries):
    """Return b_K for a selector prefix and b for one complete monitor.

    Each G call erases and refills one encryption cache entry. Only direct
    adversary lookups can reach a key seed in the selector prefix. The
    monitor pays for all lookups in both traversals, even before amplification.
    """
    if any(type(t) is not int or t < 0 for t in (g, xof_queries)):
        raise ValueError("G and XOF caps must be nonnegative integers")
    return xof_queries, 2*(xof_queries + 2*g)


def terms(users, challenges, amplified, *, profile=640, w=2**64,
          seeded=True, method="worst", xof_queries=None):
    """Return additive costs, column/row coefficients and minimum length.

    'worst' uses the two-sided certificate at 2^32 users and the union
    bound otherwise. 'union' reproduces the previous bound. 'selector'
    returns the intercept before the additional LWE term. In the seeded
    model the default XOF cap equals w. The fresh model has no XOF cap.
    """
    if profile not in DATA:
        raise ValueError("Unknown Frodo profile")
    if any(type(t) is not int or t < 1 for t in (users, challenges, w)):
        raise ValueError("Users, challenges and w must be positive integers")
    if seeded:
        key_queries, pass_queries = budgets(w, w if xof_queries is None else xof_queries)
    elif xof_queries is not None:
        raise ValueError("Fresh noise does not use an XOF cap")
    k, a = DATA[profile][:2]
    qbits = 15 if profile == 640 else 16
    N = users*challenges
    M, S = 1 << k, 1 << (2*k)
    if N > M*S:
        raise ValueError("Require N <= MS")
    if method not in ("union", "worst", "selector"):
        raise ValueError("Unknown method")
    I = S
    R = S if seeded else 1 << (16*(16*profile+64))
    g = dec = w
    r, slots = 3*w, 6*w
    length = isqrt(2*slots-1)+1
    coef = 2 if amplified else slots
    with localcontext() as ctx:
        ctx.prec = 180
        # The matrix collision term is as small as 2^(-16*1344^2-1).
        ctx.Emin = min(ctx.Emin, -qbits*profile*profile - 1)
        K = Real(4*length*length-1)/3 if amplified else Real(1)
        tau = 1+Real(comb(N, 2))/S
        delta = users * two**(-Real(a)/10)
        if method == "worst" and users == USERS:
            delta = two**(-Real(DATA[profile][-1])/1000)
        if method == "selector":
            if users != USERS:
                raise ValueError("The selector constants require 2^32 users")
            exponent = seeded_exponent(profile, key_queries) if seeded else PARAMS[profile][-1]
            delta = two**(-Real(exponent)/1000)
        rho = two**(-(1 if profile == 1344 else 2)*8*(profile+8))
        eps = Real(1)/R if seeded else rho
        values = {
            FAIL: (2*g*(2*delta).sqrt()+2*dec*(1+tau.sqrt())*eps.sqrt())**2,
            "Simulation cost": 8*(g*Real(dec).sqrt()+dec*(tau+2*two.sqrt()))*eps.sqrt(),
            "Oracle and salt loss": (N*(Real(5)/R+Real(4*r)/(M*S-N+1))).sqrt()+Real(comb(N, 2))/(2*M*S),
            "Guessing": coef*8*K*slots*tau/M,
            "Repeated seeds": coef*(Real(comb(users, 2))/I+Real(comb(N, 2))/R) if seeded else Real(0),
            "Coherent table queries": coef*4*K*pass_queries**2*max(Real(users)/I, Real(N)/R) if seeded else Real(0),
            "Public-key collision": Real(comb(users, 2))*two**(-qbits*profile*profile)/2,
            "Bad key vector": users*Real(comb(R, 2))*rho/2 if seeded else Real(0),
        }
        values[TOTAL] = sum(values.values())
        return values, (8*coef*users, 8*coef*N), length


def decision_coefficients(users, values, pair, method):
    """These coefficients multiply absolute differences of probabilities."""
    return (*pair, 2*users*values[FAIL] if method == "selector" else Real(0))


def report(users, challenges, profile, w, seeded, method, xof_queries):
    out = [terms(users, challenges, amp, profile=profile, w=w, seeded=seeded,
                 method=method, xof_queries=xof_queries) for amp in (False, True)]
    print(f"Frodo-{profile}, {method}, {'ideal table' if seeded else 'fresh'}, w={w}")
    print(f"Users {users}, challenges per user {challenges}, L={out[0][2]}")
    if seeded:
        q = w if xof_queries is None else xof_queries
        key_queries, pass_queries = budgets(w, q)
        print(f"q_XOF = {q}, b_K = {key_queries}, b = {pass_queries}")
    print(f"{'Negative log2 of additive terms':<34} {'One pass':>13} {'Amplified':>13}")
    for name in out[0][0]:
        print(f"{name:<34}" + "".join(f"{bits(v[name]):>14}" for v, _, _ in out))
    for (v, pair, _), tag in zip(out, ('one pass', 'amplified')):
        x, y, z = decision_coefficients(users, v, pair, method)
        print(f"Decision coefficients for {tag} (column, row, selector): {x}, {y}, {z:.8E}")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--users", type=int, default=USERS)
    p.add_argument("--challenges", type=int, default=2**64)
    p.add_argument("--log2-w", type=int, default=64)
    p.add_argument("--profile", type=int, choices=DATA)
    model = p.add_mutually_exclusive_group()
    model.add_argument("--fresh", action="store_true", help="Use independent words without a shared XOF")
    model.add_argument("--xof-queries", type=int, help="Cap on adversary XOF calls. Defaults to w")
    model.add_argument("--log2-xof", type=int, help="Set the XOF cap to 2 raised to this exponent")
    p.add_argument("--method", choices=("union", "worst", "selector"), default="worst")
    a = p.parse_args()
    if a.log2_w < 0:
        p.error("The exponent of w must be nonnegative")
    w = 2**a.log2_w
    if a.log2_xof is not None and a.log2_xof < 0:
        p.error("The XOF exponent must be nonnegative")
    q = a.xof_queries if a.log2_xof is None else 2**a.log2_xof
    try:
        for n in (DATA if a.profile is None else [a.profile]):
            report(a.users, a.challenges, n, w, not a.fresh, a.method, q)
    except ValueError as exc:
        p.error(str(exc))
