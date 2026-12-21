/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZEnergyGlobal

/-! # A separation at the central phosphorylation fraction -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy.Center.Energy

open Phase Sensor

def sample : State :=
  ![0.0942,0.01,0.01,0.87,25.54,0.01,9.4442,0.0058]

def rates : Fin 11 → ℝ :=
  ![5.9/0.0942,600,1035.58,1,1033.58,9.4758/(0.87*25.54),1,945.58,
    3*0.0058/(0.0942*9.4442),1,1]

/-- Both the cycle comparison and the earlier occupancy test fail. -/
theorem energy_separation :
    let k := rates
    let x := sample
    let θ := x 7 / (x 0 + x 7 + x 1)
    Growth.PositiveSteady k 1 1 35 x ∧ Global k 1 1 35 ∧
    x 6 + x 7 = 0.27 * 35 ∧ Sensor.ratio k ≤ 2 ∧
    0.6 < k 8 * 35 ∧ x 0 < 64 * x 7 ∧ (2 * θ * k 9 + 0.4 * (k 9 + k 10)) < 2 * θ * (x 6 + 1) ∧
    k 9 + k 10 + θ * k 9 < θ * ceiling (k 2) (k 3) (k 4) (k 7) := by
  intro k x θ
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> norm_num [k,rates]
  have hx : Growth.PositiveSteady k 1 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> norm_num [x,sample]
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> norm_num [x,sample,k,rates]
  refine ⟨hx,?_,by norm_num [x,sample],by norm_num [Sensor.ratio,k,rates],
    by norm_num [k,rates],by norm_num [x,sample],
    by norm_num [θ,x,sample,k,rates],
    by norm_num [θ,x,sample,k,rates,ceiling]⟩
  apply occupancy_global hk zero_lt_one one_pos hx (γ := 1 / 2)
  all_goals norm_num [x,sample,k,rates,Sensor.ratio]

end LeanTheory.CRN.Design.Critical.Copy.Center.Energy
