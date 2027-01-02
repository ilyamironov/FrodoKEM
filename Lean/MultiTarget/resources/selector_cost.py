#!/usr/bin/env python3
"""Evaluate selector-only bounds from Coherent.md for standard profiles.

The formulas count the reversible selector, including its uncomputation.
No oracle, circuit, table, or history list is allocated. The chosen operations,
other monitor components and the cost of printing the lists are excluded.
"""
import argparse
import json

if __package__:
    from . import count, digest_cost
else:
    import count
    import digest_cost


def costs(profile, users, cap, work, clock, records=None, iterations=0):
    """Use the maximum record height unless the caller supplies a smaller one."""
    if type(profile) is not int or profile not in count.PROFILES:
        raise ValueError("expected a standard Frodo profile")
    u = count.checked(users, 1)
    c = count.checked(cap, 1)
    w, q, j = map(count.checked, (work, clock, iterations))
    n = 2*q if records is None else count.checked(records)
    if n > 2*q:
        raise ValueError("record height exceeds twice the source clock")

    # Source widths for the standard profiles with salt and seed of 2*ell bits.
    data = count.banks(profile)
    field = data.ell
    salt = seed = 2*field
    key = 2*field + salt
    frame = digest_cost.costs(profile, 1)["port_bits"] + seed
    latch = data.body_bits + salt
    reply = 1 + latch + field
    work_bits = w + 1
    entry = 3 + frame + work_bits + key + field
    slots = u*c

    # CoherentPayloadBudget and PackedEvalCost.
    payload = 20 + (4*q+1) + 3*work_bits + 2*frame + u + latch + (1+key) + field
    phases = 2*(4*q+2)*(4*q+1)**2
    bank = 3*work_bits + u + reply + 1 + latch
    answer = 2 + work_bits + u + latch + (1+key)
    registers = 1 + bank + (2*q+2)*(5+key+reply) + (q+1) + 1 + 2*slots + answer
    cells = registers + phases + payload
    route = slots*(2*latch+2) + 3*work_bits**3 + 20
    unit = slots*(2*latch+7) + 15 + phases*(route+2) + 2
    bill = cells*(2*unit+1)
    time = 156*(q+1)*bill + 234*payload
    space = (q+1)*(3*bill+2+cells) + 9*payload + 2

    # Each visit includes both directions and their terminal identities.
    pair = 2*(time+1)
    one_pass = 4*q*pair
    monitor = (1+8*q)*one_pass
    return {
        "instruction_bits": payload,
        "record_bits": n*entry,
        "temporary_bits_upper": space,
        "selector_wires": n*entry + payload + space,
        "tick_charge_upper": pair,
        "listing_charge_upper": (1+4*q)*one_pass,
        "monitor_charge_upper": monitor,
        "amplified_charge_upper": (2*j+1)*monitor,
        "selector_oracle_calls": 0,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile", type=int, choices=count.PROFILES)
    for name in ("users", "cap", "work", "clock"):
        parser.add_argument(name, type=count.number)
    parser.add_argument("--records", type=count.number)
    parser.add_argument("--iterations", type=count.number, default=0)
    try:
        print(json.dumps(costs(**vars(parser.parse_args())), indent=2))
    except ValueError as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
