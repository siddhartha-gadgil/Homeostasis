#!/usr/bin/env bash
# Partial estimates for 132. Run after lake build LeanTheory.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
cd "$src/../../../.."
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$path"
for module in NineRates NineCapture NineCorner SuccessRates SuccessCorner SuccessCost SuccessCone ChemicalRates ChemicalCost ChemicalCone; do
  lean -R "$src" -o "$out/$module.olean" "$src/$module.lean" | tee "$out/$module.log"
done
for name in bounds floor_le top_lift cone; do
  grep -Fxq "'GlobalEnvZ.Chemical.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"/*.log
done
