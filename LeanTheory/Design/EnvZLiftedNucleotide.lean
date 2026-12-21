/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZLiftedGain

/-! # Cancellation of the common free sensor input -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Lifted

open Phase Sensor Filters Damping Driven Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {T : Set Point} {y : State}

variable {S : Set State} {U : Filters.Index → ℝ}

/-- The combination C X - B T receives no input from free EnvZ. -/
def contrast (k : Fin 11 → ℝ) (y x : State) := k 2 * obs y 0 x - k 1 * obs y 2 x

theorem nucleotide_peaks (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (hu : ∀ i, Peak S (obs y i) (U i)) {Z : ℝ} (hz : Peak S (contrast k y) Z) :
    (m + k 0 + k 1 + k 2) * U 0 ≤ Z + k 1 * U 3 + k 0 * U 6 ∧
    (m + k 3 + k 4 + k 1 + k 2) * U 2 ≤ Z + k 2 * U 3 ∧
    (m + k 0 + k 1) * U 0 ≤ k 1 * (U 2 + U 3) + k 0 * U 6 := by
  obtain ⟨x,hx,he,hd⟩ := at_peak hS (hu 0)
  rw [equation hm hy hS x hx] at hd
  norm_num [rhs] at hd
  have hc := congrArg (fun z => k 1 * z) (Driven.conservation hm hy hS hx)
  have h₀ : (m + k 0 + k 1) * obs y 0 x =
      -(k 1) * (obs y 2 x + obs y 3 x) + k 0 * obs y 6 x := by linarith only [hc,hd]
  have h₁ : (m + k 0 + k 1 + k 2) * obs y 0 x =
      contrast k y x - k 1 * obs y 3 x + k 0 * obs y 6 x := by
    unfold contrast
    linarith only [h₀]
  refine ⟨?_,?_,?_⟩
  · have ht := congrArg abs h₁
    rw [abs_mul,abs_of_pos (by have := hk 0; have := hk 1; have := hk 2; positivity),he] at ht
    rw [ht]
    apply (abs_add_le _ _).trans
    rw [abs_mul (k 0),abs_of_pos (hk 0)]
    apply add_le_add _ (mul_le_mul_of_nonneg_left ((hu 6).bound x hx) (hk 0).le)
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos (hk 1)]
    exact add_le_add (hz.bound x hx) (mul_le_mul_of_nonneg_left ((hu 3).bound x hx) (hk 1).le)
  · obtain ⟨w,hw,he',hd'⟩ := at_peak hS (hu 2)
    rw [equation hm hy hS w hw] at hd'
    norm_num [rhs] at hd'
    have h₂ : (m + k 3 + k 4 + k 1 + k 2) * obs y 2 w =
        -(contrast k y w + k 2 * obs y 3 w) := by
      unfold contrast
      linarith only [hd',congrArg (fun z => k 2 * z) (Driven.conservation hm hy hS hw)]
    have ht := congrArg abs h₂
    have hp := add_pos (add_pos (add_pos (add_pos hm (hk 3)) (hk 4)) (hk 1)) (hk 2)
    rw [abs_mul,abs_of_pos hp,he',abs_neg] at ht
    rw [ht]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (hk 2)]
    exact add_le_add (hz.bound w hw) (mul_le_mul_of_nonneg_left ((hu 3).bound w hw) (hk 2).le)
  have ht := congrArg abs h₀
  rw [abs_mul,abs_of_pos (add_pos (add_pos hm (hk 0)) (hk 1)),he] at ht
  rw [ht]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_neg,abs_of_pos (hk 1),abs_mul (k 0),abs_of_pos (hk 0)]
  exact add_le_add (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add ((hu 2).bound x hx) ((hu 3).bound x hx))) (hk 1).le)
    (mul_le_mul_of_nonneg_left ((hu 6).bound x hx) (hk 0).le)

theorem nucleotide_stock (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (hu : ∀ i, Peak S (obs y i) (U i)) :
    U 0 ≤ U 6 + 2 * U 3 := by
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
  by_contra! hb
  have hp : U 6 < U 0 := by linarith only [hb,(hu 3).pos]
  rcases le_total (k 0) (k 3 + k 4) with ha|ha
  · have hid : (m + (k 3 + k 4)) * contrast k y x =
        k 2 * (k 3 + k 4 - k 0) * obs y 0 x + k 0 * k 2 * obs y 6 x := by
      unfold contrast
      linarith only [hs]
    have ht := congrArg abs hid
    rw [abs_mul,abs_of_pos (add_pos hm hd'),he] at ht
    have hz' : Z ≤ k 2 * U 0 := by
      apply le_of_mul_le_mul_left _ (add_pos hm hd')
      have hq := mul_nonneg (hk 2).le (sub_nonneg.mpr ha)
      have hh := ht.le.trans (abs_add_le _ _)
      rw [abs_mul,abs_of_nonneg hq,abs_mul (k 0 * k 2),abs_of_pos (mul_pos (hk 0) (hk 2))] at hh
      linarith only [hh,h₆,mul_le_mul_of_nonneg_left ((hu 0).bound x hx) hq,
        mul_le_mul_of_nonneg_left hp.le (mul_pos (hk 0) (hk 2)).le,
        mul_nonneg (mul_pos hm (hk 2)).le (hu 0).pos]
    linarith only [hz',h₀,mul_lt_mul_of_pos_left hp (hk 0),
      mul_le_mul_of_nonneg_left (show U 3 ≤ U 0 by linarith [(hu 3).pos,(hu 6).pos]) (hk 1).le,
      mul_nonneg hm.le (hu 0).pos]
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
  linarith only [h₀',mul_lt_mul_of_pos_left hp (hk 0),mul_lt_mul_of_pos_left hb (hk 1),
    mul_le_mul_of_nonneg_left hT' (hk 1).le,mul_nonneg hm.le (hu 0).pos]

end LeanTheory.CRN.Design.Critical.Lifted
