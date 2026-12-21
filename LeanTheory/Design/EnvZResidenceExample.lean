/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZResidenceGlobal

/-! # An explicit rapid-return test and a strict example -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Filters

open Phase Sensor

/-- A kinetic certificate using weights 1, 13/10, 12/10, 11/10. -/
def rapidReturn (k : Fin 11 → ℝ) (m E R f : ℝ) : Prop :=
  Sensor.ratio k ≤ 5 ∧ Sensor.ratio k * (k 0 + m) ≤ 10 * m ∧
    loadRate m E R f ≤ k 9 ∧ 16 * m + 3 / 10 * k 2 ≤ k 1 ∧
    208 * m ≤ k 4 ∧ 288 * m ≤ k 5 * R ∧ 176 * m + k 6 ≤ k 7

theorem rapid_return_global {k : Fin 11 → ℝ} {m E R f : ℝ} {x : State}
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x)
    (hR : 30 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (h : rapidReturn k m E R f) : Global k m E R := by
  obtain ⟨ha,hu,hd,hb,ht,hp,hc⟩ := h
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (equilibrium_totals hm x hx.2) 0
  have hr : 0 < R := by linarith
  have hs : Sensor.ratio k * E ≤ x 6 := by
    linarith only [he,hR,hf,mul_le_mul_of_nonneg_right hf₀ hr.le,
      mul_le_mul_of_nonneg_right ha hE.le,hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 5]
  have hv : ReturnBound k (2/3*R) (16*m) (13/10) (12/10) (11/10) := by
    refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_,?_⟩ <;>
      linarith only [hb,ht,hp,hc,hk 3]
  apply return_global hk hm hE hx hR hf hf₀ hf₁ hs hd _ (by positivity) hv
  all_goals linarith only [mul_le_mul_of_nonneg_right hu hE.le,
    mul_le_mul_of_nonneg_left hR hm.le,mul_pos hm hE]

def returnRates : Fin 11 → ℝ :=
  ![3, 1464, 2804, 1, 2802, 1120800/9599, 1, 2800, 2100/5251, 10, 10]

def returnState : State :=
  ![89/100, 1/400, 1/400, 1/400, 9599/400, 1/400, 59/10, 1/10]

theorem return_balances :
    (∀ i, 0 < returnRates i) ∧ Growth.PositiveSteady returnRates 1 1 30 returnState ∧
      returnState 6 + returnState 7 = 1 / 5 * 30 ∧ rapidReturn returnRates 1 1 30 (1/5) := by
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [returnRates]
  · intro i
    fin_cases i <;> norm_num [returnState]
  · unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> norm_num [returnRates,returnState]
  · norm_num [returnState]
  · norm_num [rapidReturn,Sensor.ratio,loadRate,returnRates]

theorem return_strict :
    let k := returnRates
    Global k 1 1 30 ∧
      ¬ (Sensor.ratio k + 9 * (1 / (k 9 + k 10)) ≤ 6 / 5 ∨
        turnoverTest k 30 ∨ removalTest k 1 1 30 (1/5) ∨ stockTest k 1 1 30 (1/5)) := by
  obtain ⟨hk,hx,hf,hr⟩ := return_balances
  refine ⟨rapid_return_global hk one_pos one_pos hx (by norm_num) hf (by norm_num)
    (by norm_num) hr,?_⟩
  norm_num [turnoverTest,removalTest,stockTest,stockRate,ceiling,loadRate,adpFraction,
    Sensor.ratio,returnRates,min_def,max_def]

end LeanTheory.CRN.Design.Critical.Filters
