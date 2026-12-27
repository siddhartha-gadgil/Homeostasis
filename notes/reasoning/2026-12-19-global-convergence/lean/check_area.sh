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
