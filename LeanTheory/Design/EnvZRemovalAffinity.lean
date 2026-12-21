/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZRemovalTest

/-! # Testing the removal criterion using dissociation and catalytic rates -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

/-- An upper bound on the ratio of phosphorylated substrate concentration
to the effective removal constant, allowing catalytic exit as well as unbinding. -/
theorem affinity_bound (k : Fin 11 → ℝ) (m E R f D θ : ℝ) (hk : ∀ i, 0 < k i)
    (hd : loadRate m E R f ≤ D) (hd₀ : 0 ≤ D) (hf : 0 ≤ f * R)
    (hK : D ≤ k 9 + (k 9 + k 10) / 5)
    (hb : f * R ≤ θ * ((k 9 + k 10) / k 8))
    (ha : D + θ * (k 10 + D) ≤ k 0) : removalTest k m E R f := by
  have hpos := add_pos (hk 9) (hk 10)
  have hw : (k 10 + loadRate m E R f) / (k 9 + k 10) ≤ 6 / 5 :=
    (div_le_iff₀ hpos).mpr (by linarith)
  have h₁ : k 8 * (f * R) ≤ θ * (k 9 + k 10) := by
    rw [← mul_div_assoc] at hb
    rw [mul_comm]
    exact (le_div_iff₀ (hk 8)).mp hb
  have h₂ := mul_le_mul_of_nonneg_right h₁
    (div_nonneg (add_nonneg (hk 10).le hd₀) hpos.le)
  rw [mul_assoc θ,mul_div_cancel₀ _ hpos.ne'] at h₂
  have h₃ := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add (le_refl (k 10)) hd) hpos.le)
    (mul_nonneg (hk 8).le hf)
  apply le_trans (b := (1 : ℝ) + 1 / 5) _ (by norm_num)
  refine add_le_add ((div_le_iff₀ (hk 0)).mpr ?_) (max_le (by norm_num) (by linarith))
  linarith only [hd,h₂,h₃,ha]

/-- A purely dissociative affinity measurement suffices if its chemical
species and conditions agree with those of the model. -/
theorem weak_binding (k : Fin 11 → ℝ) (m E R f : ℝ) (hk : ∀ i, 0 < k i)
    (hm : 0 ≤ m) (hE : 0 < E) (hf : 0 ≤ f * R) (hp : f * R ≤ 12 * E)
    (hK : 65 * m ≤ k 9 + k 10) (hb : 4 * (f * R) ≤ k 9 / k 8)
    (ha : k 10 + 65 * m ≤ 4 * k 0) : removalTest k m E R f := by
  apply affinity_bound k m E R f (13*m) (1/4) hk _ (by positivity) hf
    (by linarith [hk 9]) _ (by linarith)
  · apply (div_le_iff₀ hE).mpr
    linarith only [mul_le_mul_of_nonneg_left hp hm]
  · linarith only [hb,div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (hk 10).le : k 9 ≤ k 9 + k 10) (hk 8).le]

end LeanTheory.CRN.Design.Sensor
