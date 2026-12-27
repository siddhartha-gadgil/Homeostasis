#!/usr/bin/env bash
# Run after lake build LeanTheory.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
cd "$src/../../../.."
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$path"
for module in NineRates NineCapture NineCorner NineCone; do
  lean -R "$src" -o "$out/$module.olean" "$src/$module.lean" | tee "$out/$module.log"
done
for name in Order.test capture Test.trap Test.cone; do
  grep -Fxq "'GlobalEnvZ.Nine.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"/*.log
done
