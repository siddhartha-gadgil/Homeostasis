/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZSparseRemoval

/-! # A separation at the central phosphorylation fraction -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Damping

open Phase Sensor

def sparseState : State :=
  ![0.0096,0.03,0.03,0.9,25.52,0.03,9.4496,0.0004]

def sparseRates : Fin 11 → ℝ :=
  ![2.99/0.0096,100,2+10.38016/0.03,1,10.38016/0.03,
    9.51016/(0.9*25.52),1,9.45016/0.03,
    1.8*0.0004/(0.0096*9.4496),0.4,0.4]

/-- Both the cycle comparison and the unweighted competition bound fail. -/
theorem sparse_separation :
    let k := sparseRates
    let x := sparseState
    let θ := x 7 / (x 0 + x 7 + x 1)
    Growth.PositiveSteady k 1 1 35 x ∧ Cut.ClassGlobal k 1 1 35 ∧
    x 6 + x 7 = 0.27 * 35 ∧ 2.4 < Sensor.ratio k ∧
    1 < 6 * k 8 * 35 ∧ k 9 + k 10 < 1 ∧
    k 9 + k 10 + θ * k 9 < θ * ceiling (k 2) (k 3) (k 4) (k 7) := by
  intro k x θ
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> norm_num [k,sparseRates]
  have hx : Growth.PositiveSteady k 1 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> norm_num [x,sparseState]
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> norm_num [x,sparseState,k,sparseRates]
  refine ⟨hx,?_,by norm_num [x,sparseState],by norm_num [Sensor.ratio,k,sparseRates],
    by norm_num [k,sparseRates],by norm_num [k,sparseRates],
    by norm_num [θ,x,sparseState,k,sparseRates,ceiling]⟩
  apply sparse_global k 1 1 35 0.27 0.25 θ x hk zero_le_one one_pos hx
    (equilibrium_totals zero_lt_one x hx.2)
  all_goals norm_num [θ,x,sparseState,k,sparseRates,Sensor.ratio]

end LeanTheory.CRN.Design.Critical.Damping
