#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd "$(dirname "$0")/.."

echo "=== 1. Banned-token scan (CarlssonExcess/ and RegistrySolution.lean) ==="
if grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|debug\.skipKernelTC|csimp)\b' CarlssonExcess/ CarlssonExcess.lean RegistrySolution.lean; then
  echo "FAIL: forbidden token found" >&2
  exit 1
fi
echo "OK: zero forbidden tokens"

echo "=== 2. Lake build ==="
lake build CarlssonExcess RegistryChallenge RegistrySolution

echo "=== 3. Axiom audit ==="
lake env lean PrintAxioms.lean

echo "=== 4. Comparator ==="
lake comparator

echo "ALL CHECKS PASSED"
