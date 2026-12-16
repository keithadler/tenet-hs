#!/usr/bin/env bash
# Usage: lean-check/prepare.sh <arena dir> <test>. The Lean Kernel Arena's tooling, moved to LEAN_TOOLCHAIN (its
# leanfile tests: Init, Std, and lean-check/eta.lean) and MATHLIB_REF/MATHLIB_REV, then the test built and exported.
set -euo pipefail
arena="$1"; test="$2"; here="$(cd "$(dirname "$0")" && pwd)"
git clone -q --depth 1 https://github.com/leanprover/lean-kernel-arena "$arena"
echo "$LEAN_TOOLCHAIN" > "$arena/tests/lean-toolchain"
sed -i -E "s|^ref: .*|ref: $MATHLIB_REF|; s|^rev: .*|rev: $MATHLIB_REV|" "$arena/tests/mathlib.yaml"
cp "$here/eta.lean" "$arena/tests/lean_check_eta.lean"
printf 'description: Lean release kernel changes (lean-check/eta.lean).\nleanfile: tests/lean_check_eta.lean\noutcome: accept\n' > "$arena/tests/eta.yaml"
cd "$arena" && uv run --with pyyaml lka.py build-test "$test"
ls -la "_build/tests/$test.ndjson"
head -c 300 "_build/tests/$test.ndjson"; echo
