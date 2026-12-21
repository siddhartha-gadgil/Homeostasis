/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenJointFixed

/-! # Attenuation at either nucleotide ordering -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}

open Lifted

/-- A small free plus ATP-bound pool suppresses transmission of removal errors. -/
theorem attenuate {U : Filters.Index → ℝ} (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (hu : ∀ i, Peak S (obs y i) (U i)) :
    (y 0 + (y 1 + y 2)) * (U 0 - 2 * U 3) ≤ (y 1 + y 2) * U 6 := by
  obtain ⟨w,hw,_⟩ := (hu 0).attained
  have hf : Continuous (contrast k y) :=
    (continuous_const.mul (Filters.cont y 0)).sub (continuous_const.mul (Filters.cont y 2))
  obtain ⟨Z,hz⟩ := peak hS.compact ⟨w,hw⟩ hf.continuousOn
  obtain ⟨h₀,h₂,h₀'⟩ := nucleotide_peaks hk hm hy hS hu hz
  obtain ⟨x,hx,he⟩ := hz.attained
  obtain ⟨g,hg,hc,hd⟩ := hS.lift x hx
  have h := hd 0
  rw [hg] at h
  have hs := stationary (u := contrast k y)
    (du := fun z => k 2 * Filters.speed k m E R 0 z - k 1 * Filters.speed k m E R 2 z)
    hx (fun z hz' => (hz.bound z hz').trans he.ge) g hg hc
    (((Filters.derivative y 0 h).const_mul (k 2)).sub ((Filters.derivative y 2 h).const_mul (k 1)))
  rw [equation hm hy hS x hx,equation hm hy hS x hx] at hs
  norm_num [rhs] at hs
  have hd' := add_pos (hk 3) (hk 4)
  have h₆ := mul_le_mul_of_nonneg_left ((hu 6).bound x hx) (mul_pos (hk 0) (hk 2)).le
  have ha₀ := hy.2 0
  have ha₇ := hy.2 7
  have ha₂ := hy.2 2
  norm_num [envz_field] at ha₀ ha₇ ha₂
  have hb : (m + k 0) * y 0 ≤ k 1 * y 1 := by
    linarith only [ha₀,ha₇,mul_pos hm (hy.1 7)]
  have hP := add_pos (hy.1 1) (hy.1 2)
  have hA := add_pos hm (hk 0)
  rcases le_or_gt (U 0) (2 * U 3) with hu₀|hu₀
  · exact (mul_nonpos_of_nonneg_of_nonpos (add_pos (hy.1 0) hP).le
      (sub_nonpos.mpr hu₀)).trans (mul_nonneg hP.le (hu 6).pos)
  rcases le_total (k 0) (k 3 + k 4) with ha|ha
  · apply le_of_mul_le_mul_left _ hA
    linarith only [nucleotide_full hk hm hy hS hu ha,
      mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hu₀.le),
      mul_nonneg (mul_pos (hk 1) (hy.1 1)).le (hu 3).pos,
      mul_nonneg (mul_pos hP hA).le (hu 3).pos,mul_nonneg (mul_pos hP hm).le (hu 6).pos]
  have hid : (m + k 0) * contrast k y x =
      -(k 1 * (k 0 - (k 3 + k 4))) * obs y 2 x + k 0 * k 2 * obs y 6 x := by
    unfold contrast
    linarith only [hs]
  have ht := congrArg abs hid
  rw [abs_mul,abs_of_pos (add_pos hm (hk 0)),he] at ht
  have hq := mul_nonneg (hk 1).le (sub_nonneg.mpr ha)
  have hh := ht.le.trans (abs_add_le _ _)
  rw [abs_mul,abs_neg,abs_of_nonneg hq,abs_mul (k 0 * k 2),
    abs_of_pos (mul_pos (hk 0) (hk 2))] at hh
  let d := m + (k 3 + k 4)
  let L := (m + k 0) * (k 2 + d) + k 1 * d
  have hd₀ : 0 < d := add_pos hm hd'
  have hC := add_pos (hk 2) hd₀
  have hL : 0 < L := add_pos (mul_pos hA hC) (mul_pos (hk 1) hd₀)
  have hT : L * (U 2 - U 3) ≤ k 0 * k 2 * U 6 := by
    unfold L d
    linarith only [hh,h₆,mul_le_mul_of_nonneg_left ((hu 2).bound x hx) hq,
      mul_le_mul_of_nonneg_left h₂ hA.le,
      mul_nonneg (mul_pos (add_pos hA (hk 1)) (add_pos hm hd')).le (hu 3).pos]
  have hX : L * (U 0 - 2 * U 3) ≤ k 0 * (k 2 + d) * U 6 := by
    apply le_of_mul_le_mul_left _ (add_pos hA (hk 1))
    have h₁ := mul_le_mul_of_nonneg_left h₀' hL.le
    have h₃ := mul_nonneg (mul_pos hA hL).le (hu 3).pos
    unfold L d at *
    linarith only [h₁,h₃,mul_le_mul_of_nonneg_left hT (hk 1).le]
  have he : d * (y 1 + y 2) = (k 2 + d) * y 1 := by
    unfold d
    linarith only [ha₂]
  have hi : (m + k 0) * (k 2 + d) * (y 0 + (y 1 + y 2)) ≤ L * (y 1 + y 2) := by
    unfold L
    linarith only [mul_le_mul_of_nonneg_left hb hC.le,congrArg (fun t => k 1 * t) he]
  apply le_of_mul_le_mul_left _ (mul_pos hA hC)
  linarith only [mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hu₀.le),
    mul_le_mul_of_nonneg_left hX hP.le,mul_nonneg (mul_pos (mul_pos hm hC) hP).le (hu 6).pos]

end LeanTheory.CRN.Design.Critical.Driven
