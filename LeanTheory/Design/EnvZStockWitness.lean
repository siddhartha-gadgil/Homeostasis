/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZStockCycle

/-! # Separation of the ADP stock criterion at positive growth -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Damping

open Phase Sensor Filters

def lowStock : State :=
  ![1/20,27/50,1/10,419/2000,279/10,1/10,13999/2000,1/2000]

def lowRates : Fin 11 → ℝ :=
  ![1,33367/360000,1214819/1080000,1,1014619/200000,12142/116901,
    1,507/100,2000001/699950,1000,1000]

theorem low_balances : (∀ i, 0 < lowRates i) ∧
    Growth.PositiveSteady lowRates (1/1000) 1 35 lowStock ∧
    envzCons lowStock = ![1,35] ∧ lowStock 6 + lowStock 7 = 1/5 * 35 := by
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [lowRates]
  · intro i
    fin_cases i <;> norm_num [lowStock]
  · unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> norm_num [lowRates,lowStock]
  · funext i
    fin_cases i <;> norm_num [envzCons,lowStock]
  · norm_num [lowStock]

theorem low_separation :
    let k := lowRates
    Cut.ClassGlobal k (1/1000) 1 35 ∧ 10 < Sensor.ratio k ∧
      ¬ (turnoverTest k 35 ∨ removalTest k (1/1000) 1 35 (1/5) ∨
        stockTest k (1/1000) 1 35 (1/5) ∨ fastCycle k (1/1000) 1 35 (1/5)) ∧
      ¬ ∃ c G : ℝ, 0 ≤ c ∧ 0 ≤ G ∧ timeTest k 1 35 (1/5) c G := by
  obtain ⟨hk,hx,tx,hf⟩ := low_balances
  refine ⟨no_transfer_data lowRates (1/1000) 1 35 (1/5) lowStock hk (by norm_num) one_pos
    hx tx (by norm_num) hf le_rfl (by norm_num) (by norm_num [productive,lowRates])
    (by norm_num [productive,lowRates]),by norm_num [Sensor.ratio,lowRates],?_,?_⟩
  · norm_num [turnoverTest,removalTest,stockTest,fastCycle,stockRate,ceiling,loadRate,
      adpFraction,Sensor.ratio,lowRates,min_def,max_def]
  · rintro ⟨c,G,hc,hG,ht⟩
    norm_num [timeTest,lowRates] at ht
    linarith

end LeanTheory.CRN.Design.Critical.Damping
