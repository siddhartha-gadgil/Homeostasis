/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenReserve

/-! # A fixed sensor split at unbounded regulator abundance -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

def reserveState (R : ℝ) : State :=
  ![0.005,0.95,0.005,0.005,0.73*R-0.005,0.005,0.27*R-0.03,0.03]

def reserveRates (R : ℝ) : Fin 11 → ℝ :=
  ![5.13*R-7,0.027*R,(54*R+4.006)/190,1,54*R+2.006,
    (0.27*R+0.01003)/(0.005*(0.73*R-0.005)),1,54*R+0.006,
    0.03006/(0.005*(0.27*R-0.03)),0.001,0.001]

/-- The conditional complex fraction remains six sevenths for all R ≥ 35.
The older free and combined pool comparisons both fail. -/
theorem reserve_family {R : ℝ} (hR : 35 ≤ R) :
    let k := reserveRates R
    let x := reserveState R
    Growth.PositiveSteady k 1 1 R x ∧ Global k 1 1 R ∧
    x 6 + x 7 = 0.27 * R ∧ x 1 = 0.95 ∧ x 7 / (x 0 + x 7) = 6 / 7 ∧
    10 < Sensor.ratio k ∧ Sensor.ratio k ≤ 20 ∧
    (x 0 + x 7 + x 1) ^ 2 < 24 * x 7 * (x 6 + x 7) := by
  intro k x
  have hr : 0 < R := by linarith
  have ha : 0 < 5.13 * R - 7 := by linarith
  have hu : 0 < 0.73 * R - 0.005 := by linarith
  have hv : 0 < 0.27 * R - 0.03 := by linarith
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> dsimp [k,reserveRates] <;> positivity
  have hx : Growth.PositiveSteady k 1 1 R x := by
    constructor
    · intro i
      fin_cases i <;> norm_num [x,reserveState] <;> linarith
    unfold Growth.Steady
    rw [envz_field]
    have hc := div_mul_cancel₀ (0.27*R+0.01003)
      (mul_pos (by norm_num : (0:ℝ) < 0.005) hu).ne'
    have hd := div_mul_cancel₀ (0.03006 : ℝ)
      (mul_pos (by norm_num : (0:ℝ) < 0.005) hv).ne'
    intro i
    fin_cases i <;> dsimp [x,reserveState,k,reserveRates] <;> linarith only [hc,hd]
  have hc : 10 < Sensor.ratio k ∧ Sensor.ratio k ≤ 20 := by
    dsimp [Sensor.ratio,k,reserveRates]
    constructor <;> field_simp <;> nlinarith
  have hp : x 6 + x 7 = 0.27 * R := by norm_num [x,reserveState]
  refine ⟨hx,reserve_global hk zero_lt_one one_pos hx (by linarith)
    (by linarith) (by linarith) (by norm_num [x,reserveState]) (Or.inl hc.2),
    hp,rfl,by norm_num [x,reserveState],hc.1,hc.2,?_⟩
  norm_num [x,reserveState]
  linarith

end LeanTheory.CRN.Design.Critical.Driven
