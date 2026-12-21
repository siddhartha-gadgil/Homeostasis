/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZOutputPools

/-! # A closed output comparison beyond the residence bound -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Damping

open Phase Sensor

namespace OutputExample

def point : State := ![0.01,0.01,0.01,0.01,25.54,0.01,8.5,0.95]

def rates : Fin 11 → ℝ :=
  ![1371,1467,2934.5,1,2932.5,2932.5/25.54,1,2930.5,4180/17,0.1,20.9]

theorem balances : (∀ i, 0 < rates i) ∧ Growth.PositiveSteady rates 1 1 35 point ∧
    envzCons point = ![1, 35] ∧ point 6 + point 7 = 0.27 * 35 := by
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [rates]
  · intro i
    fin_cases i <;> norm_num [point]
  · unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> norm_num [rates,point]
  · funext i
    fin_cases i <;> norm_num [envzCons,point]
  · norm_num [point]

/-- Even allowing the best split between the two terms of the previous
scaled comparison at S = 1, there is insufficient residence budget. -/
theorem separation :
    let k := rates
    let z := envzSteady k 0.0001 1
    Cut.ClassGlobal k 1 1 35 ∧ envzNet.IsPosSteadyState k z ∧
      z 6 + z 7 ≤ 1.2 * (point 6 + point 7) ∧ Sensor.ratio k ≤ 2 ∧
      k 9 + k 10 < 29 ∧
      ¬ ∃ G L : ℝ, Sensor.ratio k ≤ G ∧
        point 6 + 1 ≤ k 9 + L * (k 9 + k 10) ∧ G + L ≤ 2.4 := by
  obtain ⟨hk,hx,tx,hp⟩ := balances
  have hα : Sensor.ratio rates ≤ 2 := by norm_num [Sensor.ratio,rates]
  refine ⟨output_pools hk zero_le_one one_pos hx tx (by norm_num) hp (by norm_num)
    (by norm_num [Growth.Y,envzACRValue,rates]) (Or.inr ⟨by norm_num,hα⟩),
    envz_isPosSteadyState hk (by norm_num) one_pos,?_,hα,by norm_num [rates],?_⟩
  · norm_num [envzSteady,envzACRValue,rates,point]
  rintro ⟨G,L,hg,hl,h⟩
  norm_num [point,Sensor.ratio,rates] at hg hl
  linarith

end OutputExample
end LeanTheory.CRN.Design.Critical.Damping
