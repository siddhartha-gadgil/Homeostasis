/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenCapacity

/-! # Unbounded competition and removal under a supply comparison -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

def capacityState (R : ℝ) : State :=
  ![0.001,0.96,0.005,0.004,0.73*R-0.005,0.005,0.27*R-0.025,0.025]

def capacityRates (R : ℝ) : Fin 11 → ℝ :=
  ![70,0.1,(0.27216*R+0.019)/0.96,1,54.432*R+1.8,
    (0.27216*R+0.01)/(0.004*(0.73*R-0.005)),1,54.432*R,
    ((1.001+0.0864*R)*0.025)/(0.001*(0.27*R-0.025)),0.001,0.0864*R]

/-- Neither branch of the earlier free fraction test is needed. -/
theorem capacity_family {R : ℝ} (hR : 35 ≤ R) :
    let k := capacityRates R
    let x := capacityState R
    Growth.PositiveSteady k 1 1 R x ∧ Global k 1 1 R ∧
    x 6 + x 7 = 0.27 * R ∧ 19 * inputRate k 1 ≤ 20 * (x 6 + x 7) ∧
    2 * R < Sensor.ratio k ∧ k 10 = 0.32 * (x 6 + x 7) ∧
    x 7 / (x 0 + x 7) = 25 / 26 := by
  intro k x
  have hr : 0 < R := by linarith
  have hu : 0 < 0.73 * R - 0.005 := by linarith
  have hv : 0 < 0.27 * R - 0.025 := by linarith
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> dsimp [k,capacityRates] <;> positivity
  have hx : Growth.PositiveSteady k 1 1 R x := by
    constructor
    · intro i
      fin_cases i <;> norm_num [x,capacityState] <;> linarith
    unfold Growth.Steady
    rw [envz_field]
    have hc := div_mul_cancel₀ (0.27216*R+0.01)
      (mul_pos (by norm_num : (0:ℝ) < 0.004) hu).ne'
    have hd := div_mul_cancel₀ ((1.001+0.0864*R)*0.025)
      (mul_pos (by norm_num : (0:ℝ) < 0.001) hv).ne'
    intro i
    fin_cases i <;> dsimp [x,capacityState,k,capacityRates] <;>
      linarith only [hc,hd,div_mul_cancel₀ (0.27216*R+0.019) (by norm_num : (0.96:ℝ) ≠ 0)]
  have hp : x 6 + x 7 = 0.27 * R := by norm_num [x,capacityState]
  have hf : 19 * inputRate k 1 ≤ 20 * (x 6 + x 7) := by
    rw [hp]
    dsimp [inputRate,k,capacityRates]
    field_simp
    nlinarith
  refine ⟨hx,capacity_global hk zero_lt_one one_pos hx (by linarith)
    (by linarith) (by linarith) (by linarith),hp,hf,?_,?_,by norm_num [x,capacityState]⟩
  · dsimp [Sensor.ratio,k,capacityRates]
    field_simp
    nlinarith
  rw [hp]
  dsimp [k,capacityRates]
  ring

end LeanTheory.CRN.Design.Critical.Driven
