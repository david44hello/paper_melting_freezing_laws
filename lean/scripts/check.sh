#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# version 1.00 - Check the implementation, its declared dependencies and the independent statements.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ -f FROZEN_STATEMENTS_SHA256SUMS ]]; then
  sha256sum -c FROZEN_STATEMENTS_SHA256SUMS
fi
if grep -nEw 'sorry|sorryAx|admit|axiom|native_decide|unsafe|extern|implemented_by|debug.skipKernelTC|csimp' \
    Melting/*.lean Melting.lean RegistrySolution.lean PrintAxioms.lean; then
  echo 'Unexpected proof placeholder or unchecked declaration in the implementation.' >&2
  exit 1
else
  status=$?
  if [[ "$status" != 1 ]]; then exit "$status"; fi
fi
lake --no-cache build RegistrySolution PrintAxioms
lake --no-cache comparator
