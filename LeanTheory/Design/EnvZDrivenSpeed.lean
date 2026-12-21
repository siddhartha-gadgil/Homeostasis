/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenDelivery

/-! # A speed estimate for total phosphate donor -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}

/-- Bound the donor peak and the speed at which it can change using
the same transfer comparison. -/
theorem joint_speed (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hr : ∀ x ∈ S, 0.8 * y 4 ≤ x 4) (hz : 0.92 * E ≤ y 1 + y 2)
    {V : ℝ} (hv : 0 ≤ V) (hv₀ : ∀ x ∈ S, |x 4 - y 4| ≤ V) :
    let W := E * V / y 4
    ∃ D : ℝ, 0 ≤ D ∧
      (∀ x ∈ S, |Filters.speed k m E R 3 x| ≤ (k 3 + k 4 + m) * D) ∧
      3 * D ≤ 8 * (M 0 + M 3) + 14 * W ∧
      33 * M 3 ≤ 5 * (M 0 + M 3 + 1.25 * W) := by
  intro W
  let L := k 5 * y 4 + k 6 + k 7 + m
  let g := k 7 * (k 5 * y 4) / L
  let f := cycleRate k m
  have hf := cycle_positive hk hm
  have ht := mul_pos (hk 5) (hy.1 4)
  have hL : 0 < L := add_pos (add_pos (add_pos ht (hk 6)) (hk 7)) hm
  have hg : 0 < g := div_pos (mul_pos (hk 7) ht) hL
  have hmg := add_pos hm hg
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hE : 0 < E := by linarith only [he,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  have hw : 0 ≤ W := div_nonneg (mul_nonneg hE.le hv) (hy.1 4).le
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  norm_num [envz_field] at h₃ h₅
  have hi : g * (y 3 + y 5) = k 7 * y 5 := by
    unfold g
    rw [div_mul_eq_mul_div,div_eq_iff hL.ne']
    unfold L
    linarith only [congrArg (fun t => k 7 * t) h₅]
  have hj : 11 * f ≤ m + g := by
    apply le_of_mul_le_mul_right _ (add_pos (hy.1 3) (hy.1 5))
    linarith only [hi,h₃,h₅,cycle_balance hk hm hy,mul_le_mul_of_nonneg_left
      (show 11 * (y 3 + y 5) ≤ y 1 + y 2 by linarith only [he,hE,hz,hy.1 0,hy.1 7]) hf.le]
  let P := 1.25 * f * E / (m + g)
  have hp (x) (hx : x ∈ S) : x 3 ≤ P :=
    (le_div_iff₀' hmg).mpr (core_donor hk hm hy hS hr hx)
  have ha : g * (P * V / y 4) ≤ 1.25 * f * W := by
    have hid : (m + g) * (P * V / y 4) = 1.25 * f * W := by
      have hy₄ := hy.1 4
      unfold P W
      field_simp
    rw [← hid]
    apply mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hm.le)
    exact div_nonneg (mul_nonneg (by unfold P f; positivity)
      hv) (hy.1 4).le
  have hT : k 4 * M 2 ≤ f * (M 0 + M 3) := by
    have hh := nucleotide_atp hk hm hy hS h
    rw [div_mul_eq_mul_div,le_div_iff₀ (add_pos (hy.1 1) (hy.1 2))] at hh
    apply le_of_mul_le_mul_right _ (add_pos (hy.1 1) (hy.1 2))
    linarith only [mul_le_mul_of_nonneg_left hh (hk 4).le,
      congrArg (fun t => t * (M 0 + M 3)) (cycle_balance hk hm hy)]
  obtain ⟨hc,hu⟩ := free_input hk hm hy hS h hp hv₀
  let D := (k 4 * M 2 + k 7 * M 5 + m * M 3) / (k 3 + k 4 + m)
  have hd := add_pos (add_pos (hk 3) (hk 4)) hm
  have hn : 0 ≤ D := div_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (hk 4).le (h 2).pos) (mul_nonneg (hk 7).le (h 5).pos))
    (mul_nonneg hm.le (h 3).pos)) hd.le
  have hD : (k 3 + k 4 + m) * D = _ := mul_div_cancel₀ _ hd.ne'
  refine ⟨D,hn,?_,?_,?_⟩
  · intro x hx
    rw [hD,equation hm hy hS x hx]
    norm_num [rhs]
    apply le_trans (abs_sub _ _)
    refine add_le_add (le_trans (abs_sub _ _) (add_le_add ?_ ?_)) ?_
    all_goals
      rw [abs_mul,abs_of_pos (by first | exact hm | apply hk)]
      apply mul_le_mul_of_nonneg_left ((h _).bound x hx) (by first | exact hm.le | exact (hk _).le)
  · have hF : f ≤ k 4 := by
      apply (div_le_iff₀ (add_pos (add_pos (add_pos (hk 2) (hk 3)) (hk 4)) hm)).mpr
      linarith only [mul_pos (hk 4) hd]
    apply le_of_mul_le_mul_left _ hf
    linarith only [hc,hu,ha,hT,hD,mul_nonneg hf.le hw,
      mul_le_mul_of_nonneg_right (show f ≤ k 3 + k 4 + m by linarith only [hF,hk 3,hm]) hn]
  apply le_of_mul_le_mul_left _ hf
  linarith only [hu,ha,hT,mul_le_mul_of_nonneg_right hj (h 3).pos]

/-- Donor speed with the separate triangle bounds. -/
theorem donor_speed (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hr : ∀ x ∈ S, 0.8 * y 4 ≤ x 4) (hz : 0.92 * E ≤ y 1 + y 2) :
    let W := E * (M 4 + M 5) / y 4
    ∃ D : ℝ, 0 ≤ D ∧
      (∀ x ∈ S, |Filters.speed k m E R 3 x| ≤ (k 3 + k 4 + m) * D) ∧
      3 * D ≤ 8 * (M 0 + M 3) + 14 * W ∧
      33 * M 3 ≤ 5 * (M 0 + M 3 + 1.25 * W) := by
  apply joint_speed hk hm hy hS h hr hz (add_nonneg (h 4).pos (h 5).pos)
  intro x hx
  have h₁ : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  have h₂ : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hs : x 4 - y 4 = -(obs y 4 x + obs y 5 x) := by
    norm_num [obs,Filters.read]
    linarith only [h₁,h₂]
  rw [hs,abs_neg]
  exact (abs_add_le _ _).trans (add_le_add ((h 4).bound x hx) ((h 5).bound x hx))

end LeanTheory.CRN.Design.Critical.Driven
