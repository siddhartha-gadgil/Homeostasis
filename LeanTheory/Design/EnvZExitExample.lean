/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZExitFree

/-! # A separation at the central phosphorylation fraction -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy.Center.Pool

open Phase Sensor

def rareState : State :=
  ![0.00985,0.03,0.03,0.9,25.52,0.03,9.44985,0.00015]

def rareRates : Fin 11 → ℝ :=
  ![5.99/0.00985,200,2+10.3800015/0.03,1,10.3800015/0.03,
    9.5100015/(0.9*25.52),1,9.4500015/0.03,
    1.02*0.00015/(0.00985*9.44985),0.01,0.01]

/-- Both the cycle comparison and the earlier occupancy test fail. -/
theorem exit_separation :
    let k := rareRates
    let x := rareState
    let θ := x 7 / (x 0 + x 7 + x 1)
    Growth.PositiveSteady k 1 1 35 x ∧ Global k 1 1 35 ∧
    x 6 + x 7 = 0.27 * 35 ∧ Sensor.ratio k ≤ 2 ∧
    1 < 64 * k 8 * 35 ∧ (2 * θ * k 9 + 0.4 * (k 9 + k 10)) < 2 * θ * (x 6 + 1) ∧
    k 9 + k 10 + θ * k 9 < θ * ceiling (k 2) (k 3) (k 4) (k 7) := by
  intro k x θ
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> norm_num [k,rareRates]
  have hx : Growth.PositiveSteady k 1 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> norm_num [x,rareState]
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> norm_num [x,rareState,k,rareRates]
  refine ⟨hx,?_,by norm_num [x,rareState],by norm_num [Sensor.ratio,k,rareRates],
    by norm_num [k,rareRates],by norm_num [θ,x,rareState,k,rareRates],
    by norm_num [θ,x,rareState,k,rareRates,ceiling]⟩
  apply exit_free hk zero_lt_one one_pos hx (γ := 1 / 2)
  all_goals norm_num [x,rareState,k,rareRates,Sensor.ratio]

end LeanTheory.CRN.Design.Critical.Copy.Center.Pool
