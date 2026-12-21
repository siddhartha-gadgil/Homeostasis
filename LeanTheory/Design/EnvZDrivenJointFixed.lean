/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenJointPools

/-! # Fixed kinetics at arbitrarily slow growth -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

def jointRates : Fin 11 → ℝ := ![0.25,0.75,6,1,5,50,1,1000,0.18,1,100]

/-- Uniform equilibrium bounds at fixed rates and fixed totals.
The catalytic flux stays above 0.9 as growth tends to zero. -/
theorem joint_range {m : ℝ} (hm : 0 < m) (hm' : m ≤ 0.001) {y : State}
    (hy : Growth.PositiveSteady jointRates m 1 35 y) :
    8.9 ≤ y 6 + y 7 ∧ y 6 + y 7 ≤ 9.6 ∧ 0.9 ≤ jointRates 10 * y 7 ∧
    3 * (y 3 + y 5) ≤ y 7 ∧ 20 * y 7 ≤ y 1 + y 2 ∧
    8 * 35 * y 7 ≤ y 0 * (y 6 + y 7) ∧ 1 ≤ 1.8 * y 0 := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = 1 :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have ht : y 4 + y 5 + y 6 + y 7 = 35 := congrFun (equilibrium_totals hm y hy.2) 1
  have h₀ := hy.2 0
  have h₂ := hy.2 2
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  have h₇ := hy.2 7
  have hj := GrowingPair.flux hy
  norm_num [envz_field,jointRates] at h₀ h₂ h₃ h₅ h₇ hj
  have hz : 3 * y 1 = y 0 + 4 * m * (y 0 + y 7) := by linarith only [h₀,h₇]
  have hf : 5 * y 2 = 100 * y 7 + m * (y 6 + y 7 + y 3 + y 5) := by
    linarith only [h₃,h₅,hj]
  have ht' : y 2 ≤ y 1 := by linarith only [h₂,mul_pos hm (hy.1 2)]
  have hh : y 7 ≤ 0.017 * y 0 := by
    linarith only [hz,hf,ht',mul_le_mul_of_nonneg_right hm' (add_pos (hy.1 0) (hy.1 7)).le,
      mul_pos hm (add_pos (add_pos (add_pos (hy.1 6) (hy.1 7)) (hy.1 3)) (hy.1 5)),hy.1 0]
  have hy' : y 6 ≤ 9.55 := by
    apply le_of_mul_le_mul_left _ (hy.1 0)
    linarith only [h₇,hh,mul_le_mul_of_nonneg_right hm' (hy.1 7).le,hy.1 0]
  have hr : 24 ≤ y 4 := by
    linarith only [he,ht,hy',hy.1 0,hy.1 1,hy.1 2,hy.1 3]
  have hc : y 5 ≤ 0.005 * y 2 := by
    linarith only [h₃,h₅,mul_pos hm (add_pos (hy.1 3) (hy.1 5))]
  have hd : y 3 ≤ y 5 := by
    linarith only [h₅,mul_le_mul_of_nonneg_left hr (hy.1 3).le,
      mul_le_mul_of_nonneg_right hm' (hy.1 5).le,hy.1 5]
  have hu : y 1 ≤ 0.335 * y 0 := by
    linarith only [hz,hh,mul_le_mul_of_nonneg_right hm' (add_pos (hy.1 0) (hy.1 7)).le,hy.1 0]
  have ha : 0.58 ≤ y 0 := by linarith only [he,hh,hc,hd,ht',hu]
  have ha' : y 0 ≤ 1 := by linarith only [he,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  have hl : 0.016 * y 0 ≤ y 7 := by
    linarith only [hf,hz,h₂,ha,he,hy',hy.1 1,hy.1 2,
      mul_pos hm (add_pos (hy.1 0) (hy.1 7)),mul_le_mul_of_nonneg_right hm' (hy.1 2).le,
      mul_le_mul_of_nonneg_right hm'
        (add_pos (add_pos (add_pos (hy.1 6) (hy.1 7)) (hy.1 3)) (hy.1 5)).le]
  have hy₀ : 8.9 ≤ y 6 := by
    apply le_of_mul_le_mul_left _ (hy.1 0)
    linarith only [h₇,hl,mul_pos hm (hy.1 7),hy.1 0]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [hy₀,hy.1 7]
  · linarith only [hy',hh,ha']
  · change 0.9 ≤ 100 * y 7
    linarith only [ha,hl]
  · linarith only [hd,hc,ht',hu,hl,ha]
  · linarith only [hf,ht',hy.1 1,mul_pos hm
      (add_pos (add_pos (add_pos (hy.1 6) (hy.1 7)) (hy.1 3)) (hy.1 5))]
  · linarith only [hh,mul_le_mul_of_nonneg_left hy₀ (hy.1 0).le,
      mul_pos (hy.1 0) (hy.1 7),ha]
  · linarith only [ha]

/-- All eleven chemical rates and both totals are fixed. -/
theorem joint_fixed {m : ℝ} (hm : 0 < m) (hm' : m ≤ 0.001) :
    Global jointRates m 1 35 := by
  have hk : ∀ i, 0 < jointRates i := by intro i; fin_cases i <;> norm_num [jointRates]
  obtain ⟨y,hy⟩ := Growth.equilibrium_exists hk hm zero_lt_one (by norm_num : (0:ℝ) < 35)
  obtain ⟨_,hp,_,hu,hh,hx,hw⟩ := joint_range hm hm' hy
  apply joint_total hk hm zero_lt_one hy _ _ _ hu hh hx hw
  all_goals norm_num [Sensor.ratio,jointRates]
  linarith only [hp]

/-- With the same kinetics, removal exceeds any prescribed multiple
of dilution loss even while the output stays in the stated interval. -/
theorem joint_dominance (B : ℝ) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 0.001 ∧ Global jointRates m 1 35 ∧
      ∃ y : State, Growth.PositiveSteady jointRates m 1 35 y ∧
        8.9 ≤ y 6 + y 7 ∧ y 6 + y 7 ≤ 9.6 ∧ B * (m * (y 6 + y 7)) < jointRates 10 * y 7 := by
  let m := 0.001 / (1 + |B|)
  have hm : 0 < m := by unfold m; positivity
  have he : m * (1 + |B|) = 0.001 := div_mul_cancel₀ _ (by positivity)
  have hm' : m ≤ 0.001 := by linarith only [he,mul_nonneg hm.le (abs_nonneg B)]
  have hk : ∀ i, 0 < jointRates i := by intro i; fin_cases i <;> norm_num [jointRates]
  obtain ⟨y,hy⟩ := Growth.equilibrium_exists hk hm zero_lt_one (by norm_num : (0:ℝ) < 35)
  obtain ⟨hl,hu,hf,_⟩ := joint_range hm hm' hy
  refine ⟨m,hm,hm',joint_fixed hm hm',y,hy,hl,hu,?_⟩
  have hb : B * m ≤ 0.001 := by
    linarith only [hm,he,mul_le_mul_of_nonneg_right (le_abs_self B) hm.le]
  linarith only [hf,hu,mul_le_mul_of_nonneg_right hb (add_pos (hy.1 6) (hy.1 7)).le]

end LeanTheory.CRN.Design.Critical.Driven
