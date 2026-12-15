"""Classical implicit and explicit rejection on FrodoPKE, before the PKE to LWE step.

All entries are additive losses in absolute win bias.  The new tester
reports the first overlap. It uses a different PKE test from the two-test
route on page 1 of the overview. q counts G and H together. The optional
selection term uses an absolute LWE acceptance gap.
"""
from decimal import Decimal as D, localcontext
from math import comb
from Correctness.comparison import PROFILES, losses
from Correctness.correctness import DATA, USERS
from Correctness.selector import PARAMS, WIDE_CAP


def ex(x):
    return -x.ln() / D(2).ln()


def table_costs(profile, key_queries, c=2**64, q=2**65):
    """Return L, the old combined correction, and the two classical costs.

    These decimal comparisons use the displayed bounds on B_* and delta_1.
    Correctness/check.py independently certifies the zero-gap rates by
    applying the corrections to unrounded integer numerators.
    """
    if min(key_queries, c, q) < 0:
        raise ValueError("Negative query or challenge count")
    with localcontext() as ctx:
        ctx.prec = 180
        k, single = PROFILES[profile]
        size = D(2)**(2*k)
        reads = min(int(size), key_queries + USERS*c + q)
        B = D(2)**(-D(DATA[profile][-1])/1000)
        variance = USERS*D(2)**(-D(single))/size
        collision = comb(USERS, 2)
        old = B*(collision + 4*key_queries**2*USERS)/size + variance.sqrt()
        keys = B*(collision + key_queries*USERS)/size
        empirical = min(variance.sqrt(), reads*variance)
        return reads, old, keys, empirical


def classical(profile, users=USERS, c=2**64, w=2**64, t=1, key_queries=None):
    """Return old loss (t=1), maximum-based and selected event losses, and gap coefficient.

    None requests fresh tapes. A numerical key cap uses the certified
    zero-gap seeded rate and the original fresh coefficient on e_sel.
    The one-user example keeps the single-key rate, without selection.
    """
    if users not in (1, USERS) or min(w, c) < 1 or t < 0:
        raise ValueError("Require u = 1 or 2^32, positive caps and t >= 0")
    if key_queries is not None and users != USERS:
        raise ValueError("The seeded selector certificates require u = 2^32")
    k, single = PROFILES[profile]
    with localcontext() as ctx:
        ctx.prec = 160
        ctx.Emin = -40_000_000
        two = D(2)
        M, S = two**k, two**(2*k)
        q = 2*w
        pairs = users*comb(c, 2)
        collision = D(comb(users, 2))*two**(-(15 if profile == 640 else 16)*profile**2)
        fixed = ((t*q + w)/M + users*comb(c, t+1)/(S**t)
                 + (2*pairs+c*w)/(M*S) + collision)/2
        B = two**(-D(DATA[profile][-1])/1000) if users == USERS else two**(-D(single))
        d = two**(-D(PARAMS[profile][-1])/1000) if users == USERS else B
        d0 = d
        if key_queries is not None:
            _, _, keys, empirical = table_costs(profile, key_queries, c, q)
            d0 += keys + empirical
        old = losses(users, c, w, profile)["ROM direct"] if t == 1 else None
        return old, fixed + w*B, fixed + w*d0, (q*users*d if users == USERS else D(0))


def explicit(profile, users=USERS, c=2**64, g=2**64, h=2**64, d=2**64, t=1):
    """Fresh words. Return additive loss, then separate G and overlap gap coefficients.

    Theorem ClassicalExplicit.to_indCPA uses doubled bias. Here the passive
    attack has hash caps g, h+d and zero decapsulations. Both stages screen
    duplicate keys. Use the same conservative spread as the quantum rows.
    """
    if users not in (1, USERS) or min(c, g+h+d) < 1 or min(g, h, d, t) < 0:
        raise ValueError("Require supported users, positive challenge and combined caps, nonnegative budgets")
    k, single = PROFILES[profile]
    with localcontext() as ctx:
        ctx.prec = 160
        ctx.Emin = -40_000_000
        two = D(2)
        M, S = two**k, two**(2*k)
        q = g+h+d
        pairs = users*comb(c, 2)
        collision = D(comb(users, 2))*two**(-(15 if profile == 640 else 16)*profile**2)
        rate = two**(-D(PARAMS[profile][-1])/1000) if users == USERS else two**(-D(single))
        passive = ((t*q+h+d)/M + users*comb(c, t+1)/S**t
                   + 2*pairs/(M*S) + q*rate + collision)/2
        loss = passive + g*rate + d*two**(-2*k) + collision
        gap = 2*users*rate if users == USERS else D(0)
        return loss, g*gap, q*gap/2


if __name__ == "__main__":
    print("Fresh tapes. Additive entries are -log2(loss) before the PKE and LWE terms.")
    print("profile  users  challenges  old  event  selection  log2(selector coefficient)")
    for profile in PROFILES:
        for users, c in [(1, 1), (1, 2**64), (USERS, 2**64)]:
            old, event, selected, coeff = classical(profile, users, c)
            assert selected <= event
            print(profile, users, c, f"{ex(old):.4f} {ex(event):.4f} {ex(selected):.4f}",
                  f"{-ex(coeff):.3f}" if coeff else "unused")

    print("Shared expansion, u=2^32, c=2^64. The last column is the fresh break-even gap.")
    print("Costs are -log2 of the correction to the rate, before multiplying by q/2.")
    print("profile  q_XOF  L  old  new  keys  empirical")
    for profile in PROFILES:
        for cap in (2**64, WIDE_CAP):
            L, old, keys, empirical = table_costs(profile, cap)
            print(profile, cap, L, f"{ex(old):.3f} {ex(keys+empirical):.3f}",
                  f"{ex(keys):.3f} {ex(empirical):.3f}")
    print("profile  q_XOF  -log2(D0)  -log2(loss)  log2(selector coefficient)  -log2(gap)")
    for profile in PROFILES:
        diff = D(PARAMS[profile][-1] - DATA[profile][-1])/1000
        gap = (D(2)**diff-1)/(2*USERS)
        for cap in (2**64, WIDE_CAP):
            _, _, selected, coeff = classical(profile, key_queries=cap)
            d0 = D(PARAMS[profile][-1])/1000  # Certified at both caps by Correctness/check.py.
            print(profile, cap, f"{d0:.3f} {ex(selected):.4f} {-ex(coeff):.3f} {ex(gap):.2f}")
