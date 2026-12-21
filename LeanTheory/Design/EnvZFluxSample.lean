/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZFluxBudget

/-! # A growth-dominated example with slow chemical removal -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Damping

open Phase Sensor Filters

def fluxState : State :=
  ![1/100,3/20,3/10,3/10,139/5,1/5,174/25,1/25]

def fluxRates : Fin 11 → ℝ :=
  ![205,14,824/15,1,382/15,377/417,1,357/10,230/87,1/10,7/2]

theorem flux_balances : (∀ i, 0 < fluxRates i) ∧
    Growth.PositiveSteady fluxRates 1 1 35 fluxState ∧
    envzCons fluxState = ![1,35] ∧ fluxState 6 + fluxState 7 = 1/5 * 35 := by
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [fluxRates]
  · intro i
    fin_cases i <;> norm_num [fluxState]
  · unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> norm_num [fluxRates,fluxState]
  · funext i
    fin_cases i <;> norm_num [envzCons,fluxState]
  · norm_num [fluxState]

theorem flux_separation :
    let k := fluxRates
    Cut.ClassGlobal k 1 1 35 ∧ 3 < Sensor.ratio k ∧
      k 9 + 2 * (k 9 + k 10) < ceiling (k 2) (k 3) (k 4) (k 7) ∧
      k 9 < loadRate 1 1 35 (1/5) ∧ 50 * (k 10 * fluxState 7) = fluxState 6 + fluxState 7 ∧
      ¬ (turnoverTest k 35 ∨ removalTest k 1 1 35 (1/5) ∨
        stockTest k 1 1 35 (1/5) ∨ fastCycle k 1 1 35 (1/5)) ∧
      ¬ ∃ c G : ℝ, 0 ≤ c ∧ 0 ≤ G ∧ timeTest k 1 35 (1/5) c G ∧ exitTest k 35 (1/5) G := by
  obtain ⟨hk,hx,tx,hf⟩ := flux_balances
  refine ⟨capacity fluxRates 1 1 35 (1/5) fluxState hk zero_le_one one_pos
    hx tx (by norm_num) hf le_rfl (by norm_num) (by norm_num [fluxRates,fluxState,min_def]),
    by norm_num [Sensor.ratio,fluxRates],by norm_num [ceiling,fluxRates],
    by norm_num [loadRate,fluxRates],by norm_num [fluxRates,fluxState],?_,?_⟩
  · norm_num [turnoverTest,removalTest,stockTest,fastCycle,stockRate,ceiling,loadRate,
      adpFraction,Sensor.ratio,fluxRates,min_def,max_def]
  · rintro ⟨c,G,hc,hG,ht,he⟩
    norm_num [timeTest,exitTest,fluxRates] at ht he
    linarith

end LeanTheory.CRN.Design.Critical.Damping
