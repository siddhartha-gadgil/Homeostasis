/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenNucleotide

/-! # Transfer error relative to the combined nucleotide pool -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}

/-- Eliminate the free sensor peak through the ATP equation. -/
theorem cycle_split (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i)) :
    let W := E * (M 4 + M 5) / y 4
    M 5 ≤ M 3 + W ∧
    3 * M 3 ≤ 5 * ((y 3 + y 5) / (y 1 + y 2) * (M 0 + M 3) + W) := by
  intro W
  let L := k 5 * y 4 + k 6 + k 7 + m
  let g := k 7 * (k 5 * y 4) / L
  obtain ⟨hc,hu⟩ := transit_filter hk hm hy hS h
  have ht := mul_pos (hk 5) (hy.1 4)
  have hL : 0 < L := add_pos (add_pos (add_pos ht (hk 6)) (hk 7)) hm
  have hg : 0 < g := div_pos (mul_pos (hk 7) ht) hL
  have h₀ : g ≤ k 7 := by
    apply (div_le_iff₀ hL).mpr
    exact mul_le_mul_of_nonneg_left (by unfold L; linarith only [hk 6,hk 7,hm]) (hk 7).le
  have he : 0 < E := by
    have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
      congrFun (equilibrium_totals hm y hy.2) 0
    linarith only [he,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  have hw : 0 ≤ W := div_nonneg (mul_nonneg he.le (add_nonneg (h 4).pos (h 5).pos)) (hy.1 4).le
  have h₂ := hy.2 2
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  norm_num [envz_field] at h₂ h₃ h₅
  have ha := nucleotide_atp hk hm hy hS h
  have hi : g * (y 3 + y 5) = k 7 * y 5 := by
    rw [show g = _ from (rfl : g = k 7 * (k 5 * y 4) / L),div_mul_eq_mul_div,
      div_eq_iff hL.ne']
    unfold L
    linarith only [congrArg (fun t => k 7 * t) h₅]
  have hj : (m + g) * (y 3 + y 5) = k 4 * y 2 := by linarith only [hi,h₃,h₅]
  refine ⟨le_of_mul_le_mul_left (hc.trans (mul_le_mul_of_nonneg_right h₀
    (add_nonneg (h 3).pos hw))) (hk 7),?_⟩
  have hb : k 4 * M 2 ≤ (m + g) * ((y 3 + y 5) / (y 1 + y 2) * (M 0 + M 3)) := by
    rw [← mul_assoc,← mul_div_assoc,hj,mul_div_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left ha (hk 4).le
  apply le_of_mul_le_mul_left _ (add_pos hm hg)
  linarith only [hu,hb,mul_nonneg hm.le hw]


/-- The steady combined pool controls the donor error and ADP stock. -/
theorem cycle_stock (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i)) (ha : k 0 ≤ k 3 + k 4)
    (hz : 0.9 * E ≤ y 1 + y 2) (hr : E ≤ 0.043 * y 4)
    {σ : ℝ} (hσ : 1 ≤ σ) (hl : 1.5 * y 7 * σ ≤ y 1 + y 2)
    (hv : E * M 4 ≤ 0.5 * y 4 * σ * M 6) :
    (y 1 + y 2) * (M 0 - M 6) ≤ 1.5 * y 0 * σ * M 6 := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hs : 9 * (y 0 + y 7) ≤ y 1 + y 2 := by linarith only [he,hz,hy.1 3,hy.1 5]
  have hp : (y 3 + y 5) / (y 1 + y 2) ≤ 1 / 9 := by
    rw [div_le_iff₀ (add_pos (hy.1 1) (hy.1 2))]
    linarith only [he,hz,hy.1 0,hy.1 7]
  have h₀ := hy.2 0
  have h₇ := hy.2 7
  norm_num [envz_field] at h₀ h₇
  have hi : k 1 * y 1 = (k 0 + m) * y 0 + m * y 7 := by linarith only [h₀,h₇]
  have hb : 9 * k 1 * y 1 ≤ (k 0 + m) * (y 1 + y 2) := by
    linarith only [hi,mul_le_mul_of_nonneg_left hs (add_pos (hk 0) hm).le,mul_pos (hk 0) (hy.1 7)]
  have hn := nucleotide_release hk hm hy hS h ha
  have hX : 9 * (M 0 - M 6) ≤ M 3 := by
    apply le_of_mul_le_mul_left _ (mul_pos (add_pos (hk 0) hm) (add_pos (hy.1 1) (hy.1 2)))
    linarith only [hn,mul_le_mul_of_nonneg_right hb (h 3).pos,
      mul_nonneg (mul_pos hm (add_pos (hy.1 1) (hy.1 2))).le (h 6).pos]
  have hw : E * (M 4 + M 5) / y 4 ≤ 0.5 * σ * M 6 + 0.043 * M 5 := by
    rw [div_le_iff₀ (hy.1 4)]
    linarith only [hv,mul_le_mul_of_nonneg_right hr (h 5).pos]
  obtain ⟨hc,hu⟩ := cycle_split hk hm hy hS h
  have hU : M 3 ≤ 1.5 * σ * M 6 := by
    linarith only [hc,hu,hX,hw,mul_le_mul_of_nonneg_right hσ (h 6).pos,
      (h 6).pos,mul_le_mul_of_nonneg_right hp (add_nonneg (h 0).pos (h 3).pos)]
  apply le_of_mul_le_mul_left _ (add_pos (hk 0) hm)
  linarith only [hn,mul_le_mul_of_nonneg_left hU (mul_pos (hk 1) (hy.1 1)).le,
    congrArg (fun t => t * σ * M 6) hi,mul_le_mul_of_nonneg_right hl (mul_nonneg hm.le (h 6).pos)]

end LeanTheory.CRN.Design.Critical.Driven
