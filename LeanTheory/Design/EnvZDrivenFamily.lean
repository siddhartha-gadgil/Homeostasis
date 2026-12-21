/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenCapture

/-! # Rare ADP capture with fast regulator association -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

/-- A family in the measured phosphorylation range. The transfer
association and the chemical dissociation of the removal complex
have no upper bounds. -/
theorem capture_family (k : Fin 11 → ℝ) (hk : ∀ i, 0 < k i)
    (hB : k 1 ≤ 1 / 100) (hC : k 2 = 116) (hD : k 3 = 1)
    (hF : k 4 = 376 / 15) (hb : 160 / 11 ≤ k 5) (hI : k 6 = 1)
    (hJ : k 7 = 14) (hK : k 8 * k 1 ≤ 1 / 176) (hO : k 10 * k 1 ≤ 1 / 100) :
    Global k 1 1 35 ∧ ∀ x, Growth.PositiveSteady k 1 1 35 x →
      7 ≤ x 6 + x 7 ∧ x 6 + x 7 ≤ 8.1 ∧ (k 0 ≤ 1 →
        40 < min (1 / 2) ((x 0 + x 7) / (x 0 + x 7 + x 1)) * Sensor.ratio k) := by
  refine ⟨capture_global hk one_pos one_pos (by norm_num) (by linarith only [hK]),?_⟩
  intro x hx
  have tx := equilibrium_totals zero_lt_one x hx.2
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = 1 := congrFun tx 0
  have ht : x 4 + x 5 + x 6 + x 7 = 35 := congrFun tx 1
  have h₀ := hx.2 0
  have h₂ := hx.2 2
  have h₃ := hx.2 3
  have h₅ := hx.2 5
  have h₆ := hx.2 6
  have h₇ := hx.2 7
  norm_num [envz_field,hC,hD,hF,hI,hJ] at h₀ h₂ h₃ h₅ h₆ h₇
  have hf : 14 * x 5 = x 6 + x 7 + k 10 * x 7 := by linarith only [h₆,h₇]
  have hp : 376/15 * x 2 = 15*x 5 + x 3 := by linarith only [h₃,h₅]
  have ha : x 0 + x 7 ≤ k 1 * x 1 := by
    linarith only [h₀,h₇,mul_pos (hk 0) (hx.1 0)]
  have hX := ha.trans (mul_le_mul_of_nonneg_right hB (hx.1 1).le)
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    have hr : 27 ≤ x 4 := by linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 7]
    have hh : k 10 * x 7 ≤ 1/100 * x 1 := by
      linarith only [mul_le_mul_of_nonneg_left ha (hk 10).le,
        mul_le_mul_of_nonneg_right hO (hx.1 1).le,mul_pos (hk 10) (hx.1 0)]
    have htr := mul_le_mul_of_nonneg_left (mul_le_mul hb hr (by norm_num) (hk 5).le)
      (hx.1 3).le
    linarith only [he,h₂,h₅,hf,hp,h,hh,hX,htr,hx.1 0,hx.1 7]
  · linarith only [he,h₂,hf,hp,hx.1 0,hx.1 3,hx.1 7,mul_pos (hk 10) (hx.1 7)]
  intro hA
  have hg : k 1 * 10 / 21 ≤ min (1 / 2) ((x 0 + x 7) / (x 0 + x 7 + x 1)) := by
    apply le_min (by linarith)
    apply (le_div_iff₀ (add_pos (add_pos (hx.1 0) (hx.1 7)) (hx.1 1))).mpr
    linarith only [h₀,h₇,mul_le_mul_of_nonneg_right hA (hx.1 0).le,hx.1 0,hx.1 7,
      mul_le_mul_of_nonneg_right hB (add_pos (hx.1 0) (hx.1 7)).le]
  have hα : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
    (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hg hα.le)
  have hq := supply hk
  norm_num [productive,hC,hD,hF] at hq
  linarith only [hq]

end LeanTheory.CRN.Design.Critical.Driven
