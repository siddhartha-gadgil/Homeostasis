/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenSplitFree

/-! # ATP residence in the ADP peak estimate -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set Lifted

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}

/-- A common estimate across both nucleotide orderings. The extra
term counts ATP capture up to the shorter residence time. -/
theorem residence_stock (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    {U : Filters.Index → ℝ} (hu : ∀ i, Peak S (obs y i) (U i))
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) (hwd : w * (k 3 + k 4 + m) ≤ k 0 + m) :
    (k 0 + m + w * k 2) * (U 0 - U 6) ≤ 2 * k 1 * U 3 := by
  obtain ⟨v,hv,_⟩ := (hu 0).attained
  have hf : Continuous (contrast k y) :=
    (continuous_const.mul (Filters.cont y 0)).sub (continuous_const.mul (Filters.cont y 2))
  obtain ⟨Z,hz⟩ := peak hS.compact ⟨v,hv⟩ hf.continuousOn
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
  by_contra! hb
  have hp : U 6 < U 0 := by
    by_contra! hn
    exact (not_le.mpr hb) ((mul_nonpos_of_nonneg_of_nonpos
      (add_nonneg (add_pos (hk 0) hm).le (mul_nonneg hw (hk 2).le))
      (sub_nonpos.mpr hn)).trans (mul_nonneg
        (mul_pos (by norm_num) (hk 1)).le (hu 3).pos))
  rcases le_total (k 0) (k 3 + k 4) with ha|ha
  · have hid : (m + (k 3 + k 4)) * contrast k y x =
        k 2 * (k 3 + k 4 - k 0) * obs y 0 x + k 0 * k 2 * obs y 6 x := by
      unfold contrast
      linarith only [hs]
    have ht := congrArg abs hid
    rw [abs_mul,abs_of_pos (add_pos hm hd'),he] at ht
    have hz' : Z ≤ k 2 * U 0 - w * k 2 * (U 0 - U 6) := by
      apply le_of_mul_le_mul_left _ (add_pos hm hd')
      have hq := mul_nonneg (hk 2).le (sub_nonneg.mpr ha)
      have hh := ht.le.trans (abs_add_le _ _)
      rw [abs_mul,abs_of_nonneg hq,abs_mul (k 0 * k 2),abs_of_pos (mul_pos (hk 0) (hk 2))] at hh
      linarith only [hh,h₆,mul_le_mul_of_nonneg_left ((hu 0).bound x hx) hq,
        mul_le_mul_of_nonneg_right hwd (mul_pos (hk 2) (sub_pos.mpr hp)).le,
        mul_nonneg (mul_pos hm (hk 2)).le (hu 6).pos]
    linarith only [hz',h₀,hb,mul_nonneg (hk 1).le (hu 3).pos,
      mul_nonneg hm.le (hu 6).pos,mul_nonneg (hk 1).le (hu 0).pos]
  have hid : (m + k 0) * contrast k y x =
      -(k 1 * (k 0 - (k 3 + k 4))) * obs y 2 x + k 0 * k 2 * obs y 6 x := by
    unfold contrast
    linarith only [hs]
  have ht := congrArg abs hid
  rw [abs_mul,abs_of_pos (add_pos hm (hk 0)),he] at ht
  have hz' : Z ≤ k 1 * U 2 + k 2 * U 6 := by
    apply le_of_mul_le_mul_left _ (add_pos hm (hk 0))
    have hq := mul_nonneg (hk 1).le (sub_nonneg.mpr ha)
    have hh := ht.le.trans (abs_add_le _ _)
    rw [abs_mul,abs_neg,abs_of_nonneg hq,abs_mul (k 0 * k 2),
      abs_of_pos (mul_pos (hk 0) (hk 2))] at hh
    linarith only [hh,h₆,mul_le_mul_of_nonneg_left ((hu 2).bound x hx) hq,
      mul_nonneg (mul_pos (hk 1) (add_pos hm hd')).le (hu 2).pos,
      mul_nonneg (mul_pos hm (hk 2)).le (hu 6).pos]
  have hT' : U 2 ≤ U 3 + U 6 := by
    apply le_of_mul_le_mul_left _ (hk 2)
    linarith only [hz',h₂,mul_nonneg (add_pos hm hd').le (hu 2).pos]
  linarith only [h₀,hz',hb,mul_le_mul_of_nonneg_left hT' (hk 1).le,
    mul_le_mul_of_nonneg_right hw' (mul_pos (hk 2) (sub_pos.mpr hp)).le,
    mul_nonneg hm.le (hu 6).pos,mul_nonneg (hk 1).le (sub_pos.mpr hp).le]


/-- The allowed ATP fraction is bounded by the ratio of exit rates. -/
theorem residence_gain (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (hu : ∀ i, Peak S (obs y i) (M i))
    {ρ B : ℝ} (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (ha : ρ * (k 0 + m) ≤ k 3 + k 4 + m)
    (hz : 99 * (y 3 + y 5) ≤ y 1 + ρ * y 2) (ho : y 7 ≤ 0.018 * y 0)
    (hB : 0 < B) (hH : M 6 ≤ y 7 * B) (hD : M 3 ≤ (y 3 + y 5) * B) :
    M 0 ≤ 0.04 * y 0 * B := by
  let d := k 3 + k 4 + m
  let w := ρ * (k 0 + m) / d
  have hd : 0 < d := add_pos (add_pos (hk 3) (hk 4)) hm
  have hA := add_pos (hk 0) hm
  have hw : 0 ≤ w := div_nonneg (mul_nonneg hr hA.le) hd.le
  have hw' : w ≤ 1 := (div_le_one hd).mpr ha
  have he : w * d = ρ * (k 0 + m) := div_mul_cancel₀ _ hd.ne'
  have hx := residence_stock hk hm hy hS hu hw hw' (he.le.trans
    ((mul_le_mul_of_nonneg_right hr' hA.le).trans_eq (one_mul _)))
  have h₀ := hy.2 0
  have h₂ := hy.2 2
  have h₇ := hy.2 7
  norm_num [envz_field] at h₀ h₂ h₇
  let L := k 0 + m + w * k 2
  have hl : 0 < L := add_pos_of_pos_of_nonneg hA (mul_nonneg hw (hk 2).le)
  have ht : L * y 1 = (k 0 + m) * (y 1 + ρ * y 2) := by
    unfold L
    unfold d at he
    linarith only [congrArg (fun t => w * t) h₂,congrArg (fun t => t * y 2) he]
  have hi : k 1 * y 1 ≤ 1.018 * (k 0 + m) * y 0 := by
    linarith only [h₀,h₇,mul_le_mul_of_nonneg_left ho hm.le,mul_pos (hk 0) (hy.1 0)]
  have hs : 2 * k 1 * (y 3 + y 5) ≤ 0.022 * L * y 0 := by
    apply le_of_mul_le_mul_left _ hA
    linarith only [mul_le_mul_of_nonneg_left hi hl.le,
      mul_le_mul_of_nonneg_left hz (mul_pos (hk 1) hA).le,
      congrArg (fun t => k 1 * t) ht,mul_pos (mul_pos hl hA) (hy.1 0)]
  apply le_of_mul_le_mul_left _ hl
  change L * _ ≤ _ at hx
  linarith only [hx,mul_le_mul_of_nonneg_left hD (hk 1).le,
    mul_le_mul_of_nonneg_right hs hB.le,mul_le_mul_of_nonneg_left
      (hH.trans (mul_le_mul_of_nonneg_right ho hB.le)) hl.le]

end LeanTheory.CRN.Design.Critical.Driven
