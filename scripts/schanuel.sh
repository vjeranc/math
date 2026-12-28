#!/usr/bin/env bash
# Compatibility entry point for older checkouts and build instructions.
set -euo pipefail
exec "$(dirname "$0")/../Exports/Schanuel/prepare.sh" "$@"
