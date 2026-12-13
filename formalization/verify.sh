#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide)([^[:alnum:]_]|$)' \
    RiemannCurve/*.lean RiemannCurve.lean; then
  echo 'Unexpected proof bypass or declaration. Inspect the matches above.' >&2
  exit 1
fi
lake build
lake env lean Audit.lean
