/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenRelativePools

/-! # Removal occupancy tending to zero at fixed donor and output -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

def relativeState (u : ℝ) : State :=
  ![0.6,0.198,0.2-u,0.001,25.549,0.001,9.45-u,u]

def relativeRates (A u : ℝ) : Fin 11 → ℝ :=
  ![A,(0.6*(A+0.001)+0.001*u)/0.198,(1.009452+1.001*(0.2-u))/0.198,1,
    1.009452/(0.2-u),1.010451/(0.001*25.549),1,1009.45,
    (1+1.001*u)/(0.6*(9.45-u)),1,1/u]

/-- The ADP exit rate has no upper bound, and the donor can exceed
the removal complex by an arbitrarily large factor. -/
theorem relative_family {A u : ℝ} (ha : 0.25 ≤ A) (hu : 0 < u) (hu' : u ≤ 0.001) :
    let k := relativeRates A u
    let x := relativeState u
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 0.001 1 35 x ∧ Global k 0.001 1 35 ∧
      x 6 + x 7 = 0.27 * 35 ∧ k 10 * x 7 = 1 ∧ x 3 + x 5 = 0.002 ∧
      x 7 < 3 * (x 3 + x 5) ∧ k 3 + k 4 < 7 ∧ k 0 = A := by
  intro k x
  have hA : 0 < A := by linarith
  have ht : 0 < 0.2-u := by linarith
  have hy : 0 < 9.45-u := by linarith
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> dsimp [k,relativeRates] <;> positivity
  have hf := div_mul_cancel₀ 1.009452 ht.ne'
  have ho := div_mul_cancel₀ 1 hu.ne'
  have hb := div_mul_cancel₀ (0.6*(A+0.001)+0.001*u) (by norm_num : (0.198:ℝ) ≠ 0)
  have hc₀ := div_mul_cancel₀ (1.009452+1.001*(0.2-u)) (by norm_num : (0.198:ℝ) ≠ 0)
  have hi₀ := div_mul_cancel₀ 1.010451 (by norm_num : (0.001:ℝ)*25.549 ≠ 0)
  have hx : Growth.PositiveSteady k 0.001 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> dsimp [x,relativeState] <;> positivity
    unfold Growth.Steady
    rw [envz_field]
    have hs := div_mul_cancel₀ (1+1.001*u) (mul_pos (show (0:ℝ) < 0.6 by norm_num) hy).ne'
    intro i
    fin_cases i <;> dsimp [x,relativeState,k,relativeRates] <;> linarith only [hs,hf,ho,hb,hc₀,hi₀]
  refine ⟨hk,hx,?_,?_,ho,?_,?_,?_,rfl⟩
  · have hc : Sensor.ratio k * 1 ≤ 0.29 * 35 := by
      have hi : k 2 ≤ 9 * k 1 := by
        dsimp [k,relativeRates]
        apply le_of_mul_le_mul_right _ (by norm_num : (0:ℝ) < 0.198)
        linarith only [ha,hu,hb,hc₀]
      rw [mul_one]
      apply (div_le_iff₀ (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))).mpr
      linarith only [mul_le_mul_of_nonneg_right hi (hk 4).le,
        mul_pos (hk 1) (hk 3),mul_pos (hk 1) (hk 4)]
    apply relative_total hk (by norm_num) zero_lt_one hx _ _ _ _ _ hc
    all_goals norm_num [x,relativeState]
    all_goals linarith only [hu,hu']
  · dsimp [x,relativeState]; ring
  · norm_num [x,relativeState]
  · dsimp [x,relativeState]; linarith
  change 1 + 1.009452 / (0.2-u) < 7
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ ht]
  linarith only [hu']

theorem relative_unbounded (B : ℝ) :
    ∃ (k : Fin 11 → ℝ) (x : State), (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 0.001 1 35 x ∧
      Global k 0.001 1 35 ∧ x 6 + x 7 = 0.27 * 35 ∧ k 10 * x 7 = 1 ∧
      B * x 7 < x 3 + x 5 ∧ B * (k 3 + k 4) < k 0 := by
  let u := 0.001 / (1 + |B|)
  have hu : 0 < u := by unfold u; positivity
  have he : u * (1 + |B|) = 0.001 := div_mul_cancel₀ _ (by positivity)
  have hh := mul_nonneg hu.le (abs_nonneg B)
  obtain ⟨hk,hx,hg,hp,ho,hd,_,hf,ha⟩ := relative_family
    (A := 1 + 7 * |B|) (by linarith only [abs_nonneg B]) hu (by linarith only [he,hh])
  refine ⟨_,_,hk,hx,hg,hp,ho,?_,?_⟩
  · rw [hd]
    change B * u < 0.002
    linarith only [he,hu,mul_le_mul_of_nonneg_right (le_abs_self B) hu.le]
  rw [ha]
  linarith only [mul_le_mul_of_nonneg_right (le_abs_self B) (add_pos (hk 3) (hk 4)).le,
    mul_le_mul_of_nonneg_left hf.le (abs_nonneg B)]

end LeanTheory.CRN.Design.Critical.Driven
