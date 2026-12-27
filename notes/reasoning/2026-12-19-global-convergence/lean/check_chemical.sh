#!/usr/bin/env bash
# Stability certificates for 132, 133 and 134. Run after lake build LeanTheory.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
cd "$src/../../../.."
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
lake build --try-cache TauCeti.Analysis.Normed.Module.Convex
path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$path"
modules="ConvexFlow NineRates NineCapture NineCorner NineCone NineBody NineGauge NineLift NineStep NineProject NineBase"
modules+=" SuccessRates SuccessCorner SuccessCost SuccessCone SuccessBody SuccessGauge SuccessLift SuccessMix SuccessStep SuccessProject"
modules+=" ChemicalRates ChemicalCost ChemicalCone ChemicalStep ChemicalPair ChemicalBase NineSecant NineGlobal NineKernel NineEquilibrium NineClosed NineOrder ChemicalGlobal ChemicalTotals ChemicalNorm ChemicalLoss ChemicalBound ChemicalExamples"
modules+=" RegulatorRates RegulatorCone RegulatorBase RegulatorGlobal RegulatorTotals RegulatorCombined RegulatorReserve"
modules+=" OutputRoot OutputBalance OutputConstruct OutputExact OutputRange OutputMono OutputFormula OutputEndpoint"
for module in $modules; do
  lean -R "$src" -o "$out/$module.olean" "$src/$module.lean" | tee "$out/$module.log"
done
for name in bounds floor_le top_lift cone corner_step single_step pair_step Config.base_safe Config.global rate_order decay via_totals via_closed totals Config.regulator Config.shift_safe stable_with_loss decay_with_loss beyond_cutoff cutoff_le all_growth sample_growth sample_closed; do
  grep -Fxq "'GlobalEnvZ.Chemical.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"/*.log
done
for name in rates Test.cone Config.base_safe rate_order decay totals sample_growth combined sample_combined growth_reserve demand_anti sample_reserve; do
  grep -Fxq "'GlobalEnvZ.Regulator.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"/*.log
done
for name in root accounting construct realize exact_test fractions Realizes.antitone Realizes.inverse endpoint ceiling; do
  grep -Fxq "'GlobalEnvZ.Output.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"/*.log
done
