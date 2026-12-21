/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenMatchedGlobal

/-! # Separating the full ATP comparison from the residence bound -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

/-- The catalytic flux is twenty at every member of this family. -/
def matchedRates (u : ℝ) : Fin 11 → ℝ :=
  let t := 0.994-2.01*u
  let f := 29.456/t
  ![100,101.01,(f+2)*t/u,1,f,29.456/(0.003*25.547),1,29.45/0.003,
    (20+0.02*u)/(u*(9.45-0.01*u)),1,2000/u]

/-- The full ATP pool suffices even as free EnvZ tends to zero. -/
theorem matched_family {u : ℝ} (hu : 0 < u) (hu' : u ≤ 0.001) :
    let x := residenceState u
    let k := matchedRates u
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 x ∧ Global k 1 1 35 ∧
      loadRatio k 1 * (101.01*u) = 29.456 ∧ x 6 + x 7 = 0.27 * 35 ∧
      k 10 * x 7 = 20 ∧ (∀ ρ : ℝ, ρ * (k 0 + 1) ≤ k 3 + k 4 + 1 →
        x 1 + ρ * x 2 < 99 * (x 3 + x 5)) ∧
      x 0 * (x 6 + x 7) < 8 * 35 * (x 7 + 2 * (x 3 + x 5)) := by
  intro x k
  have ht : 0 < 0.994-2.01*u := by linarith only [hu']
  have hy : 0 < 9.45-0.01*u := by linarith only [hu']
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> dsimp [k,matchedRates] <;> positivity
  have hx : Growth.PositiveSteady k 1 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> dsimp [x,residenceState] <;> positivity
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> dsimp [x,residenceState,k,matchedRates] <;>
      field_simp (disch := first | positivity | linarith only [hu,hu']) <;> ring
  have hf : k 4 ≤ 30 := by
    change 29.456 / (0.994 - 2.01*u) ≤ 30
    rw [div_le_iff₀ ht]
    linarith only [hu']
  have hg : Global k 1 1 35 := by
    apply matched_test hk zero_lt_one zero_lt_one hx
    case hd =>
      have hb : k 2 * k 4 / (k 3 + k 4 + 1 + k 2) ≤ 30 := by
        rw [div_le_iff₀ (add_pos (add_pos (add_pos (hk 3) (hk 4)) zero_lt_one) (hk 2))]
        linarith only [mul_le_mul_of_nonneg_left hf (hk 2).le,hk 3,hk 4]
      apply (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 99)).trans
      norm_num [k,matchedRates]
    case hc =>
      dsimp [k,matchedRates]
      field_simp (disch := first | positivity | linarith only [hu,hu'])
      rw [div_le_iff₀ (show 0 < 9.45 - u * 0.01 by linarith only [hu'])]
      linarith only [hu,hu',sq_nonneg u,
        mul_le_mul_of_nonneg_left hu' hu.le]
    all_goals norm_num [x,residenceState]
  refine ⟨hk,hx,hg,?_,?_,?_,?_,?_⟩
  · unfold loadRatio
    rw [div_mul_eq_mul_div,div_eq_iff (mul_pos (hk 1)
      (add_pos (add_pos (hk 3) (hk 4)) zero_lt_one)).ne']
    dsimp [k,matchedRates]
    field_simp
    ring
  · norm_num [x,residenceState]
  · dsimp [k,x,matchedRates,residenceState]
    field_simp
    ring
  · intro ρ hρ
    have hr : ρ ≤ 0.32 := by
      have h : k 3 = 1 := rfl
      have h' : k 0 = 100 := rfl
      rw [h,h'] at hρ
      linarith only [hρ,hf]
    dsimp [x,residenceState]
    linarith only [hu,hu',mul_le_mul_of_nonneg_right hr ht.le]
  · dsimp [x,residenceState]
    linarith only [hu,hu']

/-- Both donor ratios and the productive competition ratio can diverge together. -/
theorem matched_unbounded (B : ℝ) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 0.001 ∧
      Growth.PositiveSteady (matchedRates u) 1 1 35 (residenceState u) ∧
      Global (matchedRates u) 1 1 35 ∧
      B * residenceState u 0 < residenceState u 3 + residenceState u 5 ∧
      B * residenceState u 1 < residenceState u 3 + residenceState u 5 ∧
      B < loadRatio (matchedRates u) 1 := by
  let u := 0.0001 / (1 + |B|)
  have hu : 0 < u := by unfold u; positivity
  have he : u * (1 + |B|) = 0.0001 := div_mul_cancel₀ _ (by positivity)
  have hu' : u ≤ 0.001 := by linarith only [he,mul_nonneg hu.le (abs_nonneg B)]
  obtain ⟨_,hx,hg,hk,_⟩ := matched_family hu hu'
  refine ⟨u,hu,hu',hx,hg,?_,?_,?_⟩
  all_goals try
    dsimp [residenceState]
    linarith only [he,hu,mul_le_mul_of_nonneg_left (le_abs_self B) hu.le]
  apply lt_of_mul_lt_mul_right _ hu.le
  linarith only [he,hu,hk,mul_le_mul_of_nonneg_left (le_abs_self B) hu.le]

end LeanTheory.CRN.Design.Critical.Driven
