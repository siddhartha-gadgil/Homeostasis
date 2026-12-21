/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenFluxPools

/-! # Unbounded catalytic speed and ATP capacity at fixed removal flux -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

def turnoverState (u : ℝ) : State :=
  ![1 - 104*u,50*u,50*u,u,25.55-u,u,9.45-2*u,2*u]

def turnoverRates (u : ℝ) : Fin 11 → ℝ :=
  ![1,(2-206*u)/(50*u),(12.45+102*u)/(50*u),1,(12.45+2*u)/(50*u),
    (12.45+2*u)/(u*(25.55-u)),1,12.45/u,(4*u+3)/((1 - 104*u)*(9.45-2*u)),1,1.5/u]

/-- Fixed removal of three units per unit time and growth replacement
of 9.45 units, with both capacities unbounded as u decreases. -/
theorem turnover_family {u : ℝ} (hu : 0 < u) (hb : u ≤ 0.001) :
    let k := turnoverRates u
    let x := turnoverState u
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 x ∧ Global k 1 1 35 ∧
      x 6 + x 7 = 0.27 * 35 ∧ k 10 * x 7 = 3 ∧
      1.5 / u = k 10 ∧ 9.45 / (100 * u) < cycleRate k 1 := by
  intro k x
  have ha : 0 < 1 - 104*u := by linarith
  have hr : 0 < 25.55-u := by linarith
  have hy : 0 < 9.45-2*u := by linarith
  have ho := div_mul_cancel₀ 1.5 hu.ne'
  have ht : 0 < 2-206*u := by linarith
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> dsimp [k,turnoverRates] <;> positivity
  have hz : 0 < 50*u := by positivity
  have hf := div_mul_cancel₀ (12.45+2*u) hz.ne'
  have hx : Growth.PositiveSteady k 1 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> dsimp [x,turnoverState] <;> positivity
    unfold Growth.Steady
    rw [envz_field]
    have hc := div_mul_cancel₀ (12.45+102*u) hz.ne'
    have hj := div_mul_cancel₀ 12.45 hu.ne'
    have hp := div_mul_cancel₀ (12.45+2*u) (mul_pos hu hr).ne'
    have hs := div_mul_cancel₀ (4*u+3) (mul_pos ha hy).ne'
    have hm := div_mul_cancel₀ (2-206*u) hz.ne'
    intro i
    fin_cases i <;> dsimp [x,turnoverState,k,turnoverRates] <;>
      linarith only [hc,hj,hp,hf,hs,hm,ho]
  refine ⟨hk,hx,?_,?_,?_,rfl,?_⟩
  · apply occupancy_pools hk zero_lt_one zero_lt_one hx
    · have := hk 4
      change (1:ℝ) ≤ 1 + k 4
      linarith
    · norm_num
    all_goals dsimp [x,turnoverState,k,turnoverRates]; linarith only [hu,hb,ho]
  · dsimp [x,turnoverState]; ring
  · dsimp [k,turnoverRates,x,turnoverState]; linarith only [ho]
  have hi := cycle_balance hk zero_lt_one hx
  change cycleRate k 1 * (50*u + 50*u) = (12.45+2*u)/(50*u) * (50*u) at hi
  rw [div_lt_iff₀ (by positivity : 0 < 100*u)]
  linarith only [hi.trans hf,hu]

theorem turnover_unbounded (B : ℝ) :
    ∃ (k : Fin 11 → ℝ) (x : State), (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 x ∧
      Global k 1 1 35 ∧ x 6 + x 7 = 0.27 * 35 ∧ k 10 * x 7 = 3 ∧
      B < k 10 ∧ B * (x 6 + x 7) < cycleRate k 1 := by
  let u := 0.001 / (1 + |B|)
  have hu : 0 < u := by unfold u; positivity
  have he : u * (1 + |B|) = 0.001 := div_mul_cancel₀ _ (by positivity)
  have hh := mul_nonneg hu.le (abs_nonneg B)
  obtain ⟨hk,hx,hg,hp,ha,ho,hf⟩ := turnover_family hu (by linarith only [he,hh])
  refine ⟨_,_,hk,hx,hg,hp,ha,?_,lt_trans ?_ hf⟩
  · rw [← ho,lt_div_iff₀ hu]
    linarith only [he,hu,mul_le_mul_of_nonneg_left (le_abs_self B) hu.le]
  rw [hp,lt_div_iff₀ (by positivity : 0 < 100*u)]
  linarith only [he,hu,mul_le_mul_of_nonneg_left (le_abs_self B) hu.le]

end LeanTheory.CRN.Design.Critical.Driven
