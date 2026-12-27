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
modules="ConvexFlow NineRates NineCapture NineCorner NineCone NineBody NineGauge NineLift NineStep NineProject NineBase NineSecant NineGlobal NineKernel NineEquilibrium NineClosed NineOrder"
if [[ ${1:-} == --success ]]; then
  modules+=" SuccessRates SuccessCone SuccessCorner SuccessCost SuccessBody SuccessGauge SuccessLift"
  modules+=" SuccessMix SuccessProject SuccessStep SuccessPair SuccessBase SuccessOrder SuccessExamples"
fi
for module in $modules; do
  echo "Checking $module"
  lean -R "$src" -o "$out/$module.olean" "$src/$module.lean" | tee "$out/$module.log"
done
for name in Order.test capture Test.trap Test.cone Shape.body Shape.safe Config.base_safe secant_step decay nine_global injective ordered closed_global rate_order; do
  grep -Fxq "'GlobalEnvZ.Nine.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"/*.log
done

if [[ ${1:-} == --success ]]; then
  for name in Order.test Test.cone Test.positive Test.negative Test.paired Test.correction allocate \
      Shape.body Shape.bind_output Shape.mix Shape.safe Shape.pure_step Test.corner_step \
      Test.single_step Test.pair_step Config.base_safe ordered rate_order near_certain; do
    grep -Fxq "'GlobalEnvZ.Success.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"/*.log
  done
fi
