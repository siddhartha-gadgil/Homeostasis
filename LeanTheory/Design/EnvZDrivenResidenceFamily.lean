/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenSupplyTest

/-! # A fixed donor pool with vanishing free and ADP-bound sensor -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

/-- Fix the output and donor amounts while ADP occupancy falls. -/
def residenceState (u : ℝ) : State :=
  ![u,u,0.994-2.01*u,0.003,25.547,0.003,9.45-0.01*u,0.01*u]

/-- The catalytic flux is twenty at every member of this family. -/
def residenceRates (u : ℝ) : Fin 11 → ℝ :=
  let t := 0.994-2.01*u
  let f := 29.456/t
  ![1,2.01,(f+2)*t/u,1,f,29.456/(0.003*25.547),1,29.45/0.003,
    (20+0.02*u)/(u*(9.45-0.01*u)),1,2000/u]

/-- The full ATP pool suffices even as free EnvZ tends to zero. -/
theorem residence_family {u : ℝ} (hu : 0 < u) (hu' : u ≤ 0.001) :
    let x := residenceState u
    let k := residenceRates u
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 x ∧ Global k 1 1 35 ∧
      loadRatio k 1 * (2.01*u) = 29.456 ∧ x 6 + x 7 = 0.27 * 35 ∧
      k 10 * x 7 = 20 ∧ 99 * (x 3 + x 5) > x 1 ∧
      x 0 * (x 6 + x 7) < 8 * 35 * (x 7 + 2 * (x 3 + x 5)) := by
  intro x k
  have ht : 0 < 0.994-2.01*u := by linarith only [hu']
  have hy : 0 < 9.45-0.01*u := by linarith only [hu']
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> dsimp [k,residenceRates] <;> positivity
  have hx : Growth.PositiveSteady k 1 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> dsimp [x,residenceState] <;> positivity
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> dsimp [x,residenceState,k,residenceRates] <;>
      field_simp (disch := first | positivity | linarith only [hu,hu']) <;> ring
  have hg : Global k 1 1 35 := by
    apply residence_slow hk zero_lt_one zero_lt_one hx
    case ha =>
      have h : k 3 = 1 := rfl
      have h' : k 0 = 1 := rfl
      linarith only [h,h',hk 4]
    all_goals norm_num [x,residenceState,k,residenceRates]
    all_goals linarith only [hu,hu']
  refine ⟨hk,hx,hg,?_,?_,?_,?_,?_⟩
  · unfold loadRatio
    rw [div_mul_eq_mul_div,div_eq_iff (mul_pos (hk 1)
      (add_pos (add_pos (hk 3) (hk 4)) zero_lt_one)).ne']
    dsimp [k,residenceRates]
    field_simp
    ring
  · norm_num [x,residenceState]
  · dsimp [k,x,residenceRates,residenceState]
    field_simp
    ring
  · norm_num [x,residenceState]
    linarith only [hu']
  · dsimp [x,residenceState]
    linarith only [hu,hu']

/-- Both donor ratios and the productive competition ratio can diverge together. -/
theorem residence_unbounded (B : ℝ) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 0.001 ∧
      Growth.PositiveSteady (residenceRates u) 1 1 35 (residenceState u) ∧
      Global (residenceRates u) 1 1 35 ∧
      B * residenceState u 0 < residenceState u 3 + residenceState u 5 ∧
      B * residenceState u 1 < residenceState u 3 + residenceState u 5 ∧
      B < loadRatio (residenceRates u) 1 := by
  let u := 0.001 / (1 + |B|)
  have hu : 0 < u := by unfold u; positivity
  have he : u * (1 + |B|) = 0.001 := div_mul_cancel₀ _ (by positivity)
  have hu' : u ≤ 0.001 := by linarith only [he,mul_nonneg hu.le (abs_nonneg B)]
  obtain ⟨_,hx,hg,hk,_⟩ := residence_family hu hu'
  refine ⟨u,hu,hu',hx,hg,?_,?_,?_⟩
  all_goals try
    dsimp [residenceState]
    linarith only [he,hu,mul_le_mul_of_nonneg_left (le_abs_self B) hu.le]
  apply lt_of_mul_lt_mul_right _ hu.le
  linarith only [he,hu,hk,mul_le_mul_of_nonneg_left (le_abs_self B) hu.le]

end LeanTheory.CRN.Design.Critical.Driven
