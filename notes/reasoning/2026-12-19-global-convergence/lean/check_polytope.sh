#!/usr/bin/env bash
# Run after lake build LeanTheory from a checkout of Homeostasis.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
cd "$src/../../../.."
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$path"
for module in PolytopeBall PolytopeWeights PolytopeRates PolytopeSecant PolytopeGauge PolytopeGlobal PolytopeSupport PolytopeKernel PolytopeEquilibrium PolytopeClosed; do
  echo "Checking $module"
  lean -R "$src" -o "$out/$module.olean" "$src/$module.lean" | tee "$out/$module.log"
done
for theorem in decay paired_global; do
  grep -Fxq "'GlobalEnvZ.Ball.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/PolytopeGlobal.log"
done
grep -Fxq "'GlobalEnvZ.Ball.closed_global' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/PolytopeClosed.log"
