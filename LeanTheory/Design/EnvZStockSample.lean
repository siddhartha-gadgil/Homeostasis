/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZStockAssay

/-! # Separation of the ADP stock criterion at positive growth -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Damping

open Phase Sensor Filters

def assayState : State :=
  ![1/20,29/100,7/50,37/100,279/10,1/10,139/20,1/20]

def assayRates : Fin 11 → ℝ :=
  ![4,69/100,64761/29000,1,50747/14000,6071/103230,
    1,507/100,20001/6950,10,10]

theorem assay_balances : (∀ i, 0 < assayRates i) ∧
    Growth.PositiveSteady assayRates (1/1000) 1 35 assayState ∧
    envzCons assayState = ![1,35] ∧ assayState 6 + assayState 7 = 1/5 * 35 := by
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [assayRates]
  · intro i
    fin_cases i <;> norm_num [assayState]
  · unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> norm_num [assayRates,assayState]
  · funext i
    fin_cases i <;> norm_num [envzCons,assayState]
  · norm_num [assayState]

theorem assay_orderings : Cut.ClassGlobal assayRates (1/1000) 1 35 := by
  obtain ⟨hk,hx,tx,hf⟩ := assay_balances
  apply orderings assayRates (1/1000) 1 35 (1/5) assayState hk (by norm_num) one_pos
    hx tx (by norm_num) hf le_rfl (by norm_num)
  all_goals norm_num [assayRates,assayState]

theorem assay_separation :
    let k := assayRates
    Cut.ClassGlobal k (1/1000) 1 35 ∧ 5/2 < Sensor.ratio k ∧
      k 1 + 1/1000 + k 0 * (k 9 + k 10 + 1/1000) /
        (k 9 + k 10 + 1/1000 + k 8 * 35) < productive k ∧
      ¬ (turnoverTest k 35 ∨ removalTest k (1/1000) 1 35 (1/5) ∨
        stockTest k (1/1000) 1 35 (1/5) ∨ fastCycle k (1/1000) 1 35 (1/5)) ∧
      ¬ ∃ c G : ℝ, 0 ≤ c ∧ 0 ≤ G ∧ timeTest k 1 35 (1/5) c G := by
  obtain ⟨hk,hx,tx,hf⟩ := assay_balances
  refine ⟨measured_release assayRates (1/1000) 1 35 (1/5) assayState hk (by norm_num) one_pos
    hx tx (by norm_num) hf le_rfl (by norm_num) (by norm_num [productive,assayRates])
    (by norm_num [productive,assayRates]),by norm_num [Sensor.ratio,assayRates],
    by norm_num [productive,assayRates],?_,?_⟩
  · norm_num [turnoverTest,removalTest,stockTest,fastCycle,stockRate,ceiling,loadRate,
      adpFraction,Sensor.ratio,assayRates,min_def,max_def]
  · rintro ⟨c,G,hc,hG,ht⟩
    norm_num [timeTest,assayRates] at ht
    linarith

end LeanTheory.CRN.Design.Critical.Damping
