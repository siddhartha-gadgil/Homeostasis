/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenCapacityFamily

/-! # Control by free and ATP-bound sensor together -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}

open Lifted

/-- If release from ADP is no faster than total chemical exit from ATP,
the nucleotide contrast retains the full free plus ATP capacity. -/
theorem nucleotide_full (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i)) (ha : k 0 ≤ k 3 + k 4) :
    (y 1 + y 2) * ((k 0 + m) * M 0 - k 0 * M 6) + k 1 * y 1 * M 0 ≤
      k 1 * y 1 * M 3 := by
  obtain ⟨w,hw,_⟩ := (h 0).attained
  have hf : Continuous (contrast k y) :=
    (continuous_const.mul (Filters.cont y 0)).sub (continuous_const.mul (Filters.cont y 2))
  obtain ⟨Z,hz⟩ := peak hS.compact ⟨w,hw⟩ hf.continuousOn
  have h₀ := (nucleotide_peaks hk hm hy hS h hz).1
  obtain ⟨x,hx,he⟩ := hz.attained
  obtain ⟨g,hg,hc,hd⟩ := hS.lift x hx
  have dh := hd 0
  rw [hg] at dh
  have hs := stationary (u := contrast k y)
    (du := fun z => k 2 * Filters.speed k m E R 0 z - k 1 * Filters.speed k m E R 2 z)
    hx (fun z hz' => (hz.bound z hz').trans he.ge) g hg hc
    (((Filters.derivative y 0 dh).const_mul (k 2)).sub
      ((Filters.derivative y 2 dh).const_mul (k 1)))
  rw [equation hm hy hS x hx,equation hm hy hS x hx] at hs
  norm_num [rhs] at hs
  have hD := add_pos hm (add_pos (hk 3) (hk 4))
  have hid : (m + (k 3 + k 4)) * contrast k y x =
      k 2 * (k 3 + k 4 - k 0) * obs y 0 x + k 0 * k 2 * obs y 6 x := by
    unfold contrast
    linarith only [hs]
  have hq := mul_nonneg (hk 2).le (sub_nonneg.mpr ha)
  have hh := (congrArg abs hid).le.trans (abs_add_le _ _)
  rw [abs_mul,abs_of_pos hD,he,abs_mul,abs_of_nonneg hq,abs_mul (k 0 * k 2),
    abs_of_pos (mul_pos (hk 0) (hk 2))] at hh
  have ht := hy.2 2
  norm_num [envz_field] at ht
  have hu : (m + (k 3 + k 4) + k 2) * ((k 0 + m) * M 0 - k 0 * M 6) +
      (m + (k 3 + k 4)) * k 1 * M 0 ≤ (m + (k 3 + k 4)) * k 1 * M 3 := by
    linarith only [hh,mul_le_mul_of_nonneg_left ((h 0).bound x hx) hq,
      mul_le_mul_of_nonneg_left ((h 6).bound x hx) (mul_pos (hk 0) (hk 2)).le,
      mul_le_mul_of_nonneg_left h₀ hD.le]
  apply le_of_mul_le_mul_left _ hD
  linarith only [mul_le_mul_of_nonneg_left hu (hy.1 1).le,
    congrArg (fun t => t * ((k 0 + m) * M 0 - k 0 * M 6)) ht]

/-- The earlier estimate without the restoring term. -/
theorem nucleotide_release (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i)) (ha : k 0 ≤ k 3 + k 4) :
    (y 1 + y 2) * ((k 0 + m) * M 0 - k 0 * M 6) ≤ k 1 * y 1 * M 3 := by
  linarith only [nucleotide_full hk hm hy hS h ha,
    mul_nonneg (mul_pos (hk 1) (hy.1 1)).le (h 0).pos]

/-- At a peak of ATP displacement, conservation bounds the driving pool. -/
theorem nucleotide_atp (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i)) :
    M 2 ≤ y 2 / (y 1 + y 2) * (M 0 + M 3) := by
  obtain ⟨x,hx,he,hs⟩ := at_peak hS (h 2)
  rw [equation hm hy hS x hx] at hs
  norm_num [rhs] at hs
  have ht := hy.2 2
  norm_num [envz_field] at ht
  have hi : (k 2 + k 3 + k 4 + m) * obs y 2 x = -k 2 * (obs y 0 x + obs y 3 x) := by
    linarith only [hs,congrArg (fun t => k 2 * t) (conservation hm hy hS hx)]
  have hp := add_pos (add_pos (add_pos (hk 2) (hk 3)) (hk 4)) hm
  have hb := congrArg abs hi
  rw [abs_mul,abs_of_pos hp,he,abs_mul,abs_neg,abs_of_pos (hk 2)] at hb
  have hc := (abs_add_le _ _).trans (add_le_add ((h 0).bound x hx) ((h 3).bound x hx))
  rw [div_mul_eq_mul_div,le_div_iff₀ (add_pos (hy.1 1) (hy.1 2))]
  apply le_of_mul_le_mul_left _ (hk 2)
  linarith only [congrArg (fun t => t * M 2) ht,congrArg (fun t => y 2 * t) hb,
    mul_le_mul_of_nonneg_left hc (mul_pos (hk 2) (hy.1 2)).le]


/-- Effective phosphorylation rate per member of the two-state pool. -/
def cycleRate (k : Fin 11 → ℝ) (m : ℝ) := k 2 * k 4 / (k 2 + k 3 + k 4 + m)

theorem cycle_positive (hk : ∀ i, 0 < k i) (hm : 0 < m) :
    0 < cycleRate k m := div_pos (mul_pos (hk 2) (hk 4))
      (add_pos (add_pos (add_pos (hk 2) (hk 3)) (hk 4)) hm)

theorem cycle_balance (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) :
    cycleRate k m * (y 1 + y 2) = k 4 * y 2 := by
  have ht := hy.2 2
  norm_num [envz_field] at ht
  unfold cycleRate
  rw [div_mul_eq_mul_div,div_eq_iff (add_pos (add_pos (add_pos (hk 2) (hk 3)) (hk 4)) hm).ne']
  linarith only [congrArg (fun t => k 4 * t) ht]

/-- Keep the finite ATP residence time in the comparison for total OmpR-P. -/
theorem cycle_bounds (hk : ∀ i, 0 < k i) (hm : 0 < m) :
    let c := (cycleRate k m + k 10) / m
    let z := c + cycleRate k m / (k 3 + k 4)
    Bounds k m (z + Sensor.ratio k) z c c c := by
  intro c z
  have hc : m * c = cycleRate k m + k 10 := mul_div_cancel₀ _ hm.ne'
  have hd := add_pos (hk 3) (hk 4)
  have hg := cycle_positive hk hm
  have hh : k 2 * k 3 / (k 3 + k 4) + productive k = k 2 := by
    unfold productive
    rw [← add_div,div_eq_iff hd.ne']
    ring
  have ht : (k 3 + k 4) * (z - c) = cycleRate k m := by
    unfold z
    rw [add_sub_cancel_left,mul_div_cancel₀ _ hd.ne']
  have hb : (k 2 + m) * (z - c) + cycleRate k m = productive k := by
    apply mul_left_cancel₀ hd.ne'
    have hi : (k 2 + k 3 + k 4 + m) * cycleRate k m = k 2 * k 4 :=
      mul_div_cancel₀ _ (add_pos (add_pos (add_pos (hk 2) (hk 3)) (hk 4)) hm).ne'
    have hj : (k 3 + k 4) * productive k = k 2 * k 4 := mul_div_cancel₀ _ hd.ne'
    linarith only [hi,hj,congrArg (fun t => (k 2 + m) * t) ht]
  have ha : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4)) (mul_pos (hk 1) hd)
  constructor
  · have hu : c ≤ z := le_add_of_nonneg_right (div_pos hg hd).le
    linarith only [hc,hg,mul_le_mul_of_nonneg_left hu hm.le,mul_pos hm ha]
  · linarith only [hb,hc,supply hk,congrArg (fun t => t * (c - z)) hh]
  · linarith only [ht,hc]
  · linarith only [hg,hc]
  · exact le_rfl
  · linarith only [hg,hc]

end LeanTheory.CRN.Design.Critical.Driven
