/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenCycleGlobal

/-! # High ATP occupancy at fixed totals -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

def atpState (u : ℝ) : State := ![u,u,1-5*u,u,25.55-u,u,9.45-u,u]

def atpRates (u : ℝ) : Fin 11 → ℝ :=
  ![1,3,(11.45-7*u)/u,1,(9.45+3*u)/(1-5*u),(9.45+3*u)/(u*(25.55-u)),1,
    (9.45+u)/u,3/(9.45-u),1,1]

/-- At fixed sensor and regulator totals the ATP-loaded fraction can be as
close to one as desired. Supply per free sensor exceeds the earlier limit. -/
theorem atp_family {u : ℝ} (hu : 0 < u) (hb : u ≤ 0.01) :
    let k := atpRates u
    let x := atpState u
    Growth.PositiveSteady k 1 1 35 x ∧ Global k 1 1 35 ∧
    x 6 + x 7 = 0.27 * 35 ∧ x 2 = 1 - 5 * u ∧
    9 * cycleRate k 1 ≤ 10 * (x 6 + x 7) ∧ inputRate k 1 * u = 9.45 + 3*u ∧
    20 * (x 6 + x 7) < 19 * inputRate k 1 := by
  intro k x
  have hr : 0 < 25.55 - u := by linarith
  have ht : 0 < 1 - 5*u := by linarith
  have ha : 0 < 11.45 - 7*u := by linarith
  have hv : 0 < 9.45 - u := by linarith
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> dsimp [k,atpRates] <;> positivity
  have hc := div_mul_cancel₀ (11.45-7*u) hu.ne'
  have hf := div_mul_cancel₀ (9.45+3*u) ht.ne'
  have hx : Growth.PositiveSteady k 1 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> norm_num [x,atpState] <;> linarith
    unfold Growth.Steady
    rw [envz_field]
    have hd := div_mul_cancel₀ (9.45+3*u) (mul_pos hu hr).ne'
    have hj := div_mul_cancel₀ (9.45+u) hu.ne'
    have hs := congrArg (fun t => t * u) (div_mul_cancel₀ 3 hv.ne')
    intro i
    fin_cases i <;> dsimp [x,atpState,k,atpRates] <;> linarith only [hc,hf,hd,hj,hs]
  have hp : x 6 + x 7 = 0.27 * 35 := by norm_num [x,atpState]
  have hs : 9 * cycleRate k 1 ≤ 10 * (x 6 + x 7) := by
    have hi := cycle_balance hk zero_lt_one hx
    change cycleRate k 1 * (u + (1 - 5*u)) = _ at hi
    have ht' : k 4 * (1 - 5*u) = 9.45 + 3*u := hf
    change _ = k 4 * (1 - 5*u) at hi
    rw [hp]
    apply le_of_mul_le_mul_right _ (add_pos hu ht)
    linarith only [hi,ht',hb]
  have hi : inputRate k 1 * u = 9.45 + 3*u := by
    have h₂ := hx.2 2
    norm_num [envz_field] at h₂
    have hi : inputRate k 1 * x 1 = k 4 * x 2 := by
      unfold inputRate
      rw [div_mul_eq_mul_div,div_eq_iff (add_pos (add_pos (hk 3) (hk 4)) zero_lt_one).ne']
      linarith only [congrArg (fun t => k 4 * t) h₂]
    exact hi.trans hf
  refine ⟨hx,cycle_global hk zero_lt_one one_pos hx ?_ (by norm_num)
    (by linarith) (by linarith) (by linarith),hp,rfl,hs,hi,?_⟩
  · have h₀ : k 0 = 1 := rfl
    have h₃ : k 3 = 1 := rfl
    linarith only [h₀,h₃,hk 4]
  rw [hp]
  apply lt_of_mul_lt_mul_right _ hu.le
  linarith only [hi,hb]

end LeanTheory.CRN.Design.Critical.Driven
