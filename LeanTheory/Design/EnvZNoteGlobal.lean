/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZNoteBoundary
public import LeanTheory.Design.EnvZNoteUnit
public import LeanTheory.Design.EnvZNoteDiameter

/-! # Global convergence for EnvZ–OmpR under growth, from nonnegative initial data

`EnvZNoteContraction.contraction`, `EnvZNoteDiameter.diameter_global` and
`EnvZNoteUnit.unit_global` assume that the trajectory stays
nonnegative. `EnvZNoteBoundary.growth_nonneg` proves forward invariance of the nonnegative orthant.
Combining them, the three results need only a nonnegative initial state:

* `contraction_of_nonneg`: if `m² > (k₆p⋆ + k₉a⋆)(k₆r⋆ + k₉y⋆)`, every growth trajectory from a
  nonnegative initial state converges to the positive equilibrium `x⋆`;
* `diameter_global_of_nonneg`: the same conclusion if `m > m₀ = max{k₂, k₃, k₁₁, k₁₁ + k₃ − k₂}`;
* `unit_global_of_nonneg`: at unit rates, `E = 1`, `0 < I ≤ 1` and every `m > 0`, the positive
  equilibrium is unique and attracts every trajectory from a nonnegative initial state.

As elsewhere in the repository, the trajectory is a hypothesis: existence is not asserted.
-/

@[expose] public section
noncomputable section
open Filter Topology Set

namespace LeanTheory.CRN.Design.Growth

/-- The two formulations of the growth trajectory agree. -/
theorem growthTrajectory_bridge {k : Fin 11 → ℝ} {m E I : ℝ} {x : ℝ → Fin 8 → ℝ}
    (hx : GrowthTrajectory k m E I x) : EnvZBoundary.GrowthTrajectory k m E I x := by
  intro t ht
  have h := hx.hasDerivWithinAt t ht
  convert h using 1
  funext i
  simp only [EnvZBoundary.growthField, growthField, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]

theorem contraction_of_nonneg {k : Fin 11 → ℝ} {m E I : ℝ} (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hE : 0 ≤ E) (hI : 0 ≤ I) {xs : Fin 8 → ℝ} (hxs : PositiveSteady k m E I xs)
    (hcond : (k 5 * xs 3 + k 8 * xs 0) * (k 5 * xs 4 + k 8 * xs 6) < m ^ 2)
    {x : ℝ → Fin 8 → ℝ} (hx : GrowthTrajectory k m E I x) (h0 : ∀ i, 0 ≤ x 0 i) :
    Tendsto x atTop (𝓝 xs) :=
  contraction hk hm hxs hcond hx
    (EnvZBoundary.growth_nonneg hk hm.le hE hI (growthTrajectory_bridge hx) h0)

/-- **Paper Prop. 9.6 from a nonnegative initial state.** If all rates are positive and
`m > max{k₂, k₃, k₁₁, k₁₁ + k₃ − k₂}` (paper indexing), every growth trajectory from a
nonnegative initial state converges to the positive equilibrium `x⋆`. -/
theorem diameter_global_of_nonneg {k : Fin 11 → ℝ} {m E I : ℝ} (hk : ∀ i, 0 < k i)
    (hm : max (max (k 1) (k 2)) (max (k 10) (k 10 + k 2 - k 1)) < m)
    (hE : 0 ≤ E) (hI : 0 ≤ I) {xs : Fin 8 → ℝ} (hxs : PositiveSteady k m E I xs)
    {x : ℝ → Fin 8 → ℝ} (hx : GrowthTrajectory k m E I x) (h0 : ∀ i, 0 ≤ x 0 i) :
    Tendsto x atTop (𝓝 xs) :=
  diameter_global hk hm hxs hx
    (EnvZBoundary.growth_nonneg hk ((hk 1).le.trans
      ((le_max_left _ _).trans ((le_max_left _ _).trans hm.le))) hE hI
      (growthTrajectory_bridge hx) h0)

theorem unit_global_of_nonneg {m I : ℝ} (hm : 0 < m) (hI0 : 0 < I) (hI : I ≤ 1) :
    ∃! xs, PositiveSteady (fun _ => 1) m 1 I xs ∧
      ∀ x : ℝ → Fin 8 → ℝ, GrowthTrajectory (fun _ => 1) m 1 I x →
        (∀ i, 0 ≤ x 0 i) → Tendsto x atTop (𝓝 xs) := by
  obtain ⟨xs, ⟨hxs, hconv⟩, huniq⟩ := Unit.unit_global hm hI0 hI
  refine ⟨xs, ⟨hxs, fun x hx h0 => hconv x hx ?_⟩, fun ys hys => huniq ys ⟨hys.1, ?_⟩⟩
  · exact EnvZBoundary.growth_nonneg (fun _ => one_pos) hm.le zero_le_one hI0.le
      (growthTrajectory_bridge hx) h0
  · intro x hx hnn
    exact hys.2 x hx (hnn 0 le_rfl)

end LeanTheory.CRN.Design.Growth

