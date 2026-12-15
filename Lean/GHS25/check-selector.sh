#!/bin/sh
# Keep the original selector-only entry point.
set -eu
exec sh "$(dirname -- "$0")/../check.sh" --selector-only "$@"
