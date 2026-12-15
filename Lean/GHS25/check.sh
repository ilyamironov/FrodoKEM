#!/bin/sh
# GHS25 classical and quantum reductions, selector proofs, replay and numerics.
set -eu
exec sh "$(dirname -- "$0")/../check.sh" --ghs25 "$@"
