#!/usr/bin/env bash
# Run after lake build LeanTheory.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
cd "$src/../../../.."
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
lake build --try-cache TauCeti.Topology.MapClusterPt TauCeti.Topology.OmegaLimit
path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$path"
for module in OmegaLimit Observable; do
  lean -R "$src" -o "$out/$module.olean" "$src/$module.lean" | tee "$out/$module.log"
done
for name in omega_alternative observable_interval repeated_levels; do
  grep -Fxq "'GlobalEnvZ.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"/*.log
done
