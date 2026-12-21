/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZStockCycle

/-! # Stability from relative sensor occupations and rate orderings -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Damping

open Phase Sensor Filters

/-- A version using the total phosphorylated fraction without free-pool data. -/
theorem measured_release (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (ha : productive k ≤ k 0 * (k 9 + k 10) / (k 9 + k 10 + k 8 * (f * R)))
    (hd : productive k ≤ k 9 + 2 * (k 9 + k 10)) :
    Cut.ClassGlobal k m E R :=
  local_release k m E R f (f*R) x hk hm hE hx tx hR hf hf₀ hf₁ (by linarith [hx.1 7]) ha hd

/-- The free fraction of the ADP pool is exactly the equilibrium
correction to the release rate. -/
theorem available (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (ha : productive k * (x 0 + x 7) ≤ (k 1 + m) * (x 0 + x 7) + k 0 * x 0)
    (hd : loadRate m E R f ≤ k 9 ∨ productive k ≤ k 9 + 2 * (k 9 + k 10)) :
    Cut.ClassGlobal k m E R := by
  apply local_effective k m E R f (x 6) x hk hm hE hx tx hR hf hf₀ hf₁ le_rfl _ hd
  have h := hx.2 7
  norm_num [envz_field] at h
  have he : k 0 * (k 9 + k 10 + m) / (k 9 + k 10 + m + k 8 * x 6) =
      k 0 * x 0 / (x 0 + x 7) := by
    rw [div_eq_div_iff (add_pos (add_pos_of_pos_of_nonneg (add_pos (hk 9) (hk 10)) hm)
      (mul_pos (hk 8) (hx.1 6))).ne' (add_pos (hx.1 0) (hx.1 7)).ne']
    linarith only [congrArg (fun z => k 0 * z) h]
  rw [he,← sub_le_iff_le_add',le_div_iff₀ (add_pos (hx.1 0) (hx.1 7))]
  linarith only [ha]

/-- A comparison using only three chemical rates and the equilibrium
distribution of sensor. -/
theorem distribution (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (ho : k 4 ≤ k 10) (ht : x 2 ≤ x 1)
    (h : k 4 * x 2 * (x 0 + x 7) ≤ k 0 * x 0 * x 1) :
    Cut.ClassGlobal k m E R := by
  have h₂ := hx.2 2
  have h₃ := hx.2 3
  have h₅ := hx.2 5
  have h₆ := hx.2 6
  have h₇ := hx.2 7
  norm_num [envz_field] at h₂ h₃ h₅ h₆ h₇
  have hq : productive k * x 1 ≤ (k 4 + m) * x 2 := by
    unfold productive
    rw [div_mul_eq_mul_div,div_le_iff₀ (add_pos (hk 3) (hk 4))]
    linarith only [congrArg (fun z => k 4 * z) h₂,
      mul_nonneg (mul_nonneg hm (hx.1 2).le) (hk 3).le]
  apply available k m E R f x hk hm hE hx tx hR hf hf₀ hf₁
  · apply le_of_mul_le_mul_right _ (hx.1 1)
    have hp := (add_pos (hx.1 0) (hx.1 7)).le
    linarith only [h,mul_le_mul_of_nonneg_right hq hp,
      mul_le_mul_of_nonneg_right ht (mul_nonneg hm hp),
      mul_nonneg (mul_nonneg (hk 1).le hp) (hx.1 1).le]
  right
  have hr : 0 < R := by linarith
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun tx 0
  have hm' : m ≤ k 4 := by
    have h₀ : x 2 ≤ x 6 + x 7 := by
      linarith [hx.1 0,hx.1 1,hx.1 3,hx.1 5,hx.1 7,mul_le_mul_of_nonneg_right hf₀ hr.le]
    apply le_of_mul_le_mul_right _ (hx.1 2)
    linarith only [h₃,h₅,h₆,h₇,mul_le_mul_of_nonneg_left h₀ hm,
      mul_nonneg hm (hx.1 3).le,mul_nonneg hm (hx.1 5).le,mul_pos (hk 10) (hx.1 7)]
  have hh : productive k ≤ k 4 + m := le_of_mul_le_mul_right
    (hq.trans (mul_le_mul_of_nonneg_left ht (add_nonneg (hk 4).le hm))) (hx.1 1)
  linarith [hk 9]

/-- Simple relative orderings suffice with no fitted absolute rate. -/
theorem orderings (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (ho : k 4 ≤ k 10) (ha : k 4 ≤ k 0)
    (hh : x 7 ≤ x 0) (hz : 2 * x 2 ≤ x 1) :
    Cut.ClassGlobal k m E R := by
  apply distribution k m E R f x hk hm hE hx tx hR hf hf₀ hf₁ ho (by linarith [hx.1 2])
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha
    (hx.1 0).le) (hx.1 1).le)
  linarith only [mul_le_mul_of_nonneg_left hh (mul_pos (hk 4) (hx.1 2)).le,
    mul_le_mul_of_nonneg_left hz (mul_pos (hk 4) (hx.1 0)).le]

end LeanTheory.CRN.Design.Critical.Damping
