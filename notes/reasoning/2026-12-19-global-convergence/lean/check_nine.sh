#!/usr/bin/env bash
# Run after lake build LeanTheory.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
cd "$src/../../../.."
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$path"
lake build --try-cache TauCeti.Analysis.Normed.Module.Convex
for module in ConvexFlow NineRates NineCapture NineCorner NineCone NineBody NineGauge NineLift NineStep NineProject NineBase NineSecant NineGlobal NineKernel NineEquilibrium NineClosed NineOrder; do
  echo "Checking $module"
  lean -R "$src" -o "$out/$module.olean" "$src/$module.lean" | tee "$out/$module.log"
done
for name in Order.test capture Test.trap Test.cone Shape.body Shape.safe Config.base_safe secant_step decay nine_global injective ordered closed_global rate_order; do
  grep -Fxq "'GlobalEnvZ.Nine.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"/*.log
done
