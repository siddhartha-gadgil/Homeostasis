#!/usr/bin/env bash
# Area contraction from note 147. Run after lake build LeanTheory.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
cd "$src/../../../.."
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
lake build --try-cache TauCeti.Analysis.Normed.Module.Convex
path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$path"
python3 -B "$src/../computations/emit_area.py" "$out"
modules="ConvexFlow NineRates NineCapture NineCorner NineCone NineBody NineGauge NineLift NineStep NineProject NineBase NineSecant NineGlobal"
modules+=" AffineHull AffineTerms AffineCheck AffineCapture DeliveryRule DeliveryField EqualRates"
modules+=" AreaData AreaOperators AreaGenerated AreaBody AreaWedge AreaFlow AreaSystem AreaPeak AreaTangent AreaTube AreaInward AreaScore AreaSpeed AreaUniform AreaContact AreaOrbit AreaBasin"
for module in $modules; do
  dir="$src"
  case "$module" in AreaOperators|AreaGenerated) dir="$out" ;; esac
  echo "$module"
  lean -j2 -DwarningAsError=true -R "$dir" -o "$out/$module.olean" "$dir/$module.lean" | tee "$out/$module.log"
done
for name in Cert.complete Cert.spans body contraction tangent velocity_variation transverse Support.shifted Support.output Support.supply Support.bound Support.sharp of_core Support.transverse exclude_basin inward tube_step score_pos adjusted_step uniform_regular separate move_inward core_exclusion basin_core Orbit.omega full_basin global_attractor; do
  grep -Fxq "'GlobalEnvZ.Area.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"/*.log
done

# The global theorem also needs the checked local Hurwitz proof.
# Reuse the 196 verified blocks for this exact toolchain and theory revision.
if [[ ${1:-} == --global ]]; then
  blocksrc="$src/../../2026-12-19-growth-stability/computations"
  blocks=".lake/growth-blocks/$(PYTHONPATH="$blocksrc" python3 -B -c 'import verify_blocks as v; print(v.build_key())')"
  if [[ ! -f "$blocks/EnvZVerified.olean" ]]; then
    echo "First run python3 $blocksrc/verify_blocks.py --jobs 1" >&2
    exit 1
  fi
  export LEAN_PATH="$out:$blocks:$path"
  for module in SuccessRates SuccessCorner SuccessCost SuccessCone SuccessBody SuccessGauge SuccessLift SuccessMix SuccessStep SuccessProject ChemicalRates ChemicalCost ChemicalCone ChemicalStep ChemicalPair ChemicalBase NineKernel NineEquilibrium NineClosed NineOrder ChemicalGlobal AreaGlobal RobustLocal RobustLimit; do
    echo "$module"
    lean -j2 -DwarningAsError=true -R "$src" -o "$out/$module.olean" "$src/$module.lean" | tee "$out/$module.log"
  done
  grep -Fxq "'GlobalEnvZ.Robust.compact_radius' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/RobustLimit.log"
  for name in local_trap area_global peak_global peak_exists_unique; do
    grep -Fxq "'GlobalEnvZ.Area.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/AreaGlobal.log"
  done
fi
