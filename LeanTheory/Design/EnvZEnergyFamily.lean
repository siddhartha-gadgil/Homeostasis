/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZEnergyBranch

/-! # A high competition family at fixed chemical exit and growth -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy.Center.Energy

open Phase Sensor Set Real


def loaded (R : ℝ) : State :=
  ![0.82,0.01,0.01,0.1,R - 9.46,0.01,9.4,0.05]

def kinetics (R : ℝ) : Fin 11 → ℝ :=
  ![1/82,88,963,1,961,95.2/(R - 9.46),1,950,0.15/(0.82*9.4),1,1]

/-- Increasing regulator abundance with a compensating change of transfer
association. The phosphorylated concentration is fixed. -/
theorem loaded_global {R : ℝ} (hr : 35 ≤ R) :
    let k := kinetics R
    let y := loaded R
    Growth.PositiveSteady k 1 1 R y ∧ Global k 1 1 R ∧ y 6 + y 7 = 9.45 ∧
    10 < ratio k ∧ k 0 * ratio k < 1 ∧ 0.6 < k 8 * R ∧ 1 / 2 < (y 0 + y 7) / (y 0 + y 7 + y 1) := by
  intro k y
  have hv : 0 < R - 9.46 := by linarith
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> norm_num [k,kinetics]
    linarith
  have hy : Growth.PositiveSteady k 1 1 R y := by
    constructor
    · intro i
      fin_cases i <;> norm_num [y,loaded]
      linarith
    unfold Growth.Steady
    rw [envz_field]
    have hn : R - 473 / 50 ≠ 0 := by linarith
    have hn' : R * 50 - 473 ≠ 0 := by linarith
    intro i
    fin_cases i <;> norm_num [k,y,kinetics,loaded] <;> field_simp <;> ring
  refine ⟨hy,?_,by norm_num [y,loaded],by norm_num [ratio,k,kinetics],
    by norm_num [ratio,k,kinetics],by norm_num [k,kinetics]; linarith,
    by norm_num [y,loaded]⟩
  apply thirty hk zero_lt_one one_pos hy
  all_goals norm_num [k,y,kinetics,loaded]
  all_goals linarith

end LeanTheory.CRN.Design.Critical.Copy.Center.Energy
