#!/usr/bin/env python3
"""Evaluate the public-key digest loader bounds in BitStreaming.md.

Standard profiles, u = index + 1. The caller supplies the serialized public
packet. The accounting charges the input bits consumed by the decoder. It
excludes IETF conversion, typed-list construction, and all adaptive steps.
"""
import argparse
import json

if __package__:
    from . import count
else:
    import count


def costs(profile, users, cap=1, scratch=0, iterations=0, probes=0, cache=False):
    """Use integer arithmetic and never instantiate a key, oracle, or gate list."""
    if profile not in count.PROFILES or type(cache) is not bool:
        raise ValueError("expected a standard profile and a Boolean cache flag")
    u = count.checked(users, 1)
    c = count.checked(cap, 1)
    w, j, t = map(count.checked, (scratch, iterations, probes))
    i = u - 1
    data = count.banks(profile)
    k, f, b = data.key_bits, data.ell, data.body_bits
    z = seed = 2*f  # Standard variant only.
    m = max(k, b + z + f) + 1 + f
    port = 1 + 2*seed + 512*profile + 1025 + m + f
    packet = u*k + u*f + u*c*(z + 3*f + b)
    if cache:
        packet += u*profile**2*count.PROFILES[profile][0]

    # BitRowsExact and BitShortRowsPrint.
    rows = u*f
    tokens = (rows**2 + 5*rows)//2 + u*(6*rows + 22) + 4
    fixed_bits = tokens*(23 + 2*port)
    fixed_states = fixed_bits + 2*u*u*k + 2 - 2*u
    bits = u*k + 2*(f + 8)
    states = k + 2*f + 20
    steps = (k + 2)*u + 2*f + 19

    # Each unary generator emits u*slope + offset ones at i = u - 1.
    # Width, printer clock, output bits, gate list, boot and whole script.
    meters = [(f, w), (k + 2, 2*f + 19), (k, 2*(f + 8)),
              (f + 8, 0), (f + 8, 1), (f + 8, 7)]
    controls = states + sum(2*slope + offset + 2 for slope, offset in meters)
    print_time = steps + sum((slope + 1)*i + slope + offset + 2
                             for slope, offset in meters)
    print_space = controls + 70 + 21*i + 3*packet + 8*print_time

    # BitShortRowsPhysical.ceiling and BitShortRowsBudget.tensor_charge.
    passes = 2*j + 1
    queries = passes*(2*u)
    local = 25*port + 4
    query = 4*queries*(6*m**3 + 2*m**2 + 3*m) + m
    span = port + rows + w + 1
    primitives = passes*(u*(f + 2*local + 4 + 2*query) + 12) + j*(6*span + 12)
    unit = local + 2*t + 6*span + 9 + query
    coins = 2*queries*m
    tensor = m**3 + 1
    return {
        "public_packet_bits": packet, "port_bits": port, "field_bits": m,
        "fixed_tokens": tokens, "fixed_output_bits": fixed_bits,
        "fixed_printer_states": fixed_states, "fixed_printer_steps": i + fixed_states,
        "compact_output_bits": bits, "compact_printer_states": states,
        "compact_printer_steps": steps, "all_print_states": controls,
        "all_print_steps": print_time, "all_print_space_bits": print_space,
        "digest_wires": rows, "instructions": u*(f + 8), "passes": passes,
        "private_calls": queries, "seed_bits": coins, "tensor_charge": tensor,
        "primitive_upper": primitives,
        "loader_time_upper": print_time + bits + coins + primitives + tensor,
        "loader_space_upper_bits": print_space + coins + unit + tensor,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", type=int, choices=tuple(count.PROFILES), default=640)
    parser.add_argument("--users", type=count.number, default=1)
    parser.add_argument("--cap", type=count.number, default=1)
    parser.add_argument("--scratch", type=count.number, default=0, help="additional work bits")
    parser.add_argument("--iterations", type=count.number, default=0, help="amplification index j")
    parser.add_argument("--probes", type=count.number, default=0, help="flag workspace parameter t")
    parser.add_argument("--cache", action="store_true", help="include supplied matrix bits in the packet")
    try:
        result = costs(**vars(parser.parse_args()))
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
