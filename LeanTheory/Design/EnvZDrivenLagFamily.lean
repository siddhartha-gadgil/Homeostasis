/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenLagGlobal

/-! # An interval of phosphorylation fractions with rapid ADP release -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

def lagState (u : ℝ) : State := ![u,u,1-5*u,u,35-1001*u,u,999*u,u]

def lagRates (u : ℝ) : Fin 11 → ℝ :=
  ![1/u,1/u+2,(2+993*u)/u,1,1003*u/(1-5*u),1003/(35-1001*u),1,
    1001,3/(999*u),1,1]

/-- The phosphorylated pool ranges from arbitrarily small to 30 percent.
All members violate the release ordering and free sensor supply comparison. -/
theorem lag_family {u : ℝ} (hu : 0 < u) (hb : u ≤ 0.0105) :
    let k := lagRates u
    let x := lagState u
    Growth.PositiveSteady k 1 1 35 x ∧ Global k 1 1 35 ∧
    x 6 + x 7 = 1000 * u ∧ x 2 = 1 - 5 * u ∧
    92 * cycleRate k 1 ≤ 100 * (x 6 + x 7) ∧ inputRate k 1 = 1003 ∧
    k 3 + k 4 < k 0 ∧ 20 * (x 6 + x 7) < 19 * inputRate k 1 := by
  intro k x
  have hr : 0 < 35 - 1001*u := by linarith
  have ht : 0 < 1 - 5*u := by linarith
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> dsimp [k,lagRates] <;> positivity
  have hf := div_mul_cancel₀ (1003*u) ht.ne'
  have hx : Growth.PositiveSteady k 1 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> dsimp [x,lagState] <;> positivity
    unfold Growth.Steady
    rw [envz_field]
    have ha := div_mul_cancel₀ 1 hu.ne'
    have hc := div_mul_cancel₀ (2+993*u) hu.ne'
    have hd := congrArg (fun t => t * u) (div_mul_cancel₀ 1003 hr.ne')
    have hs := congrArg (fun t => t * u)
      (div_mul_cancel₀ 3 (mul_pos (by norm_num : (0:ℝ) < 999) hu).ne')
    intro i
    fin_cases i <;> dsimp [x,lagState,k,lagRates] <;> linarith only [ha,hc,hf,hd,hs]
  have hp : x 6 + x 7 = 1000 * u := by dsimp [x,lagState]; ring
  have hs : 92 * cycleRate k 1 ≤ 100 * (x 6 + x 7) := by
    have hi := cycle_balance hk zero_lt_one hx
    change cycleRate k 1 * (u + (1 - 5*u)) = 1003*u/(1-5*u) * (1-5*u) at hi
    rw [hp]
    apply le_of_mul_le_mul_right _ (add_pos hu ht)
    linarith only [hi,hf,mul_le_mul_of_nonneg_right hb hu.le,hu]
  have hi : inputRate k 1 = 1003 := by
    have h₂ := hx.2 2
    norm_num [envz_field] at h₂
    have hi : inputRate k 1 * x 1 = k 4 * x 2 := by
      unfold inputRate
      rw [div_mul_eq_mul_div,div_eq_iff (add_pos (add_pos (hk 3) (hk 4)) zero_lt_one).ne']
      linarith only [congrArg (fun t => k 4 * t) h₂]
    exact mul_right_cancel₀ hu.ne' (hi.trans hf)
  refine ⟨hx,lag_global hk zero_lt_one one_pos hx (by norm_num)
    (by linarith) (by linarith),hp,rfl,hs,hi,?_,by linarith⟩
  have ha : 90 < 1/u := (lt_div_iff₀ hu).mpr (by linarith)
  have hd : 1003*u/(1-5*u) < 12 := (div_lt_iff₀ ht).mpr (by linarith)
  dsimp [k,lagRates]
  linarith

end LeanTheory.CRN.Design.Critical.Driven
