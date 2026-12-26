#!/usr/bin/env bash
# Run after lake build LeanTheory from a checkout of Homeostasis.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
cd "$src/../../../.."
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$path"
for module in PolytopeBall ConvexFlow BoxRates BoxData BoxWeights BoxBall BoxWitness BoxInterpolate BoxInvariant BoxSecant BoxGlobal BoxKernel BoxEquilibrium BoxClosed; do
  echo "Checking $module"
  lean -R "$src" -o "$out/$module.olean" "$src/$module.lean" | tee "$out/$module.log"
done
for theorem in decay box_global; do
  grep -Fxq "'GlobalEnvZ.Box.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/BoxGlobal.log"
done
grep -Fxq "'GlobalEnvZ.Box.closed_global' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/BoxClosed.log"

# The physical time theorem imports both families.
if [[ ${1:-} == --both ]]; then
  for module in PolytopeWeights PolytopeRates PolytopeSecant PolytopeGauge PolytopeGlobal PolytopeSupport PolytopeKernel PolytopeEquilibrium PolytopeClosed PhysicalRates; do
    echo "Checking $module"
    lean -R "$src" -o "$out/$module.olean" "$src/$module.lean" | tee "$out/$module.log"
  done
  grep -Fxq "'GlobalEnvZ.Physical.independent' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/PhysicalRates.log"
fi
