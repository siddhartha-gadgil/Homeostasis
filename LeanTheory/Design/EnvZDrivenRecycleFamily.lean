/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenRecycleGlobal

/-! # Unbounded capacity at fixed phosphorylation and complex abundance -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

def recycleState (u : ℝ) : State :=
  ![0.92 - 102*u,50*u,50*u,u,25.55-u,u,9.37,0.08]

def recycleRates (u : ℝ) : Fin 11 → ℝ :=
  ![1,(1.92-204*u)/(50*u),(9.522+102*u)/(50*u),1,(9.522+2*u)/(50*u),
    (9.522+2*u)/(u*(25.55-u)),1,9.522/u,0.232/((0.92-102*u)*9.37),1,0.9]

/-- The removal complex exceeds one sixteenth of ADP-loaded sensor while
ATP-cycle capacity can exceed any prescribed multiple of replacement. -/
theorem recycle_family {u : ℝ} (hu : 0 < u) (hb : u ≤ 0.001) :
    let k := recycleRates u
    let x := recycleState u
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 x ∧ Global k 1 1 35 ∧
      x 6 + x 7 = 0.27 * 35 ∧ x 0 < 16 * x 7 ∧
      9.45 / (100 * u) < cycleRate k 1 := by
  intro k x
  have ha : 0 < 0.92 - 102*u := by linarith
  have hr : 0 < 25.55-u := by linarith
  have ht : 0 < 1.92-204*u := by linarith
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> dsimp [k,recycleRates] <;> positivity
  have hz : 0 < 50*u := by positivity
  have hf := div_mul_cancel₀ (9.522+2*u) hz.ne'
  have hx : Growth.PositiveSteady k 1 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> dsimp [x,recycleState] <;> positivity
    unfold Growth.Steady
    rw [envz_field]
    have hc := div_mul_cancel₀ (9.522+102*u) hz.ne'
    have hj := div_mul_cancel₀ 9.522 hu.ne'
    have hp := div_mul_cancel₀ (9.522+2*u) (mul_pos hu hr).ne'
    have hs := div_mul_cancel₀ 0.232 (mul_pos ha (show (0:ℝ) < 9.37 by norm_num)).ne'
    have hm := div_mul_cancel₀ (1.92-204*u) hz.ne'
    intro i
    fin_cases i <;> dsimp [x,recycleState,k,recycleRates] <;>
      linarith only [hc,hj,hp,hf,hs,hm]
  refine ⟨hk,hx,?_,?_,?_,?_⟩
  · apply recycle_pools hk zero_lt_one zero_lt_one hx
    · have := hk 4
      change (1:ℝ) ≤ 1 + k 4
      linarith
    all_goals norm_num [x,recycleState,k,recycleRates]
    all_goals linarith
  · norm_num [x,recycleState]
  · norm_num [x,recycleState]; linarith
  have hi := cycle_balance hk zero_lt_one hx
  change cycleRate k 1 * (50*u + 50*u) = (9.522+2*u)/(50*u) * (50*u) at hi
  rw [div_lt_iff₀ (by positivity : 0 < 100*u)]
  linarith only [hi.trans hf,hu]

theorem recycle_unbounded (B : ℝ) :
    ∃ (k : Fin 11 → ℝ) (x : State), (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 x ∧
      Global k 1 1 35 ∧ x 6 + x 7 = 0.27 * 35 ∧ x 0 < 16 * x 7 ∧
      B * (x 6 + x 7) < cycleRate k 1 := by
  let u := 0.001 / (1 + |B|)
  have hu : 0 < u := by unfold u; positivity
  have he : u * (1 + |B|) = 0.001 := div_mul_cancel₀ _ (by positivity)
  have hh := mul_nonneg hu.le (abs_nonneg B)
  obtain ⟨hk,hx,hg,hp,ha,hf⟩ := recycle_family hu (by linarith only [he,hh])
  refine ⟨_,_,hk,hx,hg,hp,ha,lt_trans ?_ hf⟩
  rw [hp,lt_div_iff₀ (by positivity : 0 < 100*u)]
  linarith only [he,hu,mul_le_mul_of_nonneg_left (le_abs_self B) hu.le]

end LeanTheory.CRN.Design.Critical.Driven
