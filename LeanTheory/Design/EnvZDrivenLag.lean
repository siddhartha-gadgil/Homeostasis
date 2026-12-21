/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenSpeed

/-! # Control ATP lag using the speed of phosphate transfer -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}

/-- Bounding the speed of donor displacement permits either ordering
of the nucleotide release rates. -/
theorem lag_release (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i)) {D : ℝ} (hn : 0 ≤ D)
    (hd : ∀ x ∈ S, |Filters.speed k m E R 3 x| ≤ (k 3 + k 4 + m) * D) :
    (y 1 + y 2) * ((k 0 + m) * M 0 - k 0 * M 6) ≤ k 1 * y 1 * (M 3 + D) := by
  let d := k 3 + k 4 + m
  let l := k 2 + d
  have hp : 0 < d := add_pos (add_pos (hk 3) (hk 4)) hm
  have hl : 0 < l := add_pos (hk 2) hp
  let Q := fun x => l * obs y 2 x + k 2 * obs y 3 x
  obtain ⟨x,hx,he,hs⟩ := at_peak hS (h 0)
  obtain ⟨v,hv,hmx⟩ := hS.compact.exists_isMaxOn ⟨x,hx⟩
    (show Continuous Q from (continuous_const.mul (Filters.cont y 2)).add
      (continuous_const.mul (Filters.cont y 3))).abs.continuousOn
  obtain ⟨g,hg,hc,hg'⟩ := hS.lift v hv
  have dh := hg' 0
  rw [hg] at dh
  have hq := stationary (u := Q) (du := fun z =>
    l * Filters.speed k m E R 2 z + k 2 * Filters.speed k m E R 3 z) hv
    (fun z hz => hmx hz) g hg hc
    (((Filters.derivative y 2 dh).const_mul l).add ((Filters.derivative y 3 dh).const_mul (k 2)))
  rw [equation hm hy hS v hv 2] at hq
  norm_num [rhs] at hq
  have hi : l * Q v = k 2 * Filters.speed k m E R 3 v - l * k 2 * obs y 0 v := by
    have ht := congrArg (fun t => l * k 2 * t) (conservation hm hy hS hv)
    unfold Q l d at *
    linarith only [hq,ht]
  have hb := (congrArg abs hi).le.trans (abs_sub _ _)
  rw [abs_mul,abs_of_pos hl,abs_mul,abs_of_pos (hk 2),abs_mul,
    abs_of_pos (mul_pos hl (hk 2))] at hb
  have hQ : |Q x| ≤ k 2 * M 0 + d * D := by
    apply le_of_mul_le_mul_left _ hl
    have hh : |Q x| ≤ |Q v| := hmx hx
    have h₁ : k 2 * (d * D) ≤ l * (d * D) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hp.le) (mul_nonneg hp.le hn)
    linarith only [hb,h₁,mul_le_mul_of_nonneg_left hh hl.le,
      mul_le_mul_of_nonneg_left (hd v hv) (hk 2).le,
      mul_le_mul_of_nonneg_left ((h 0).bound v hv) (mul_pos hl (hk 2)).le]
  rw [equation hm hy hS x hx] at hs
  norm_num [rhs] at hs
  have ho : (k 0 + m + k 1) * obs y 0 x =
      k 0 * obs y 6 x - k 1 * (obs y 2 x + obs y 3 x) := by
    linarith only [hs,congrArg (fun t => k 1 * t) (conservation hm hy hS hx)]
  have ha := (congrArg abs ho).le.trans (abs_sub _ _)
  rw [abs_mul,abs_of_pos (add_pos (add_pos (hk 0) hm) (hk 1)),he,
    abs_mul,abs_of_pos (hk 0),abs_mul,abs_of_pos (hk 1)] at ha
  have hu : l * |obs y 2 x + obs y 3 x| ≤ k 2 * M 0 + d * (D + M 3) := by
    have hi : l * (obs y 2 x + obs y 3 x) = Q x + d * obs y 3 x := by
      unfold Q l
      ring
    rw [← abs_of_pos hl,← abs_mul,hi]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_of_pos hp]
    linarith only [hQ,mul_le_mul_of_nonneg_left ((h 3).bound x hx) hp.le]
  have hw : l * ((k 0 + m) * M 0 - k 0 * M 6) ≤ k 1 * d * (M 3 + D) := by
    have h₁ := mul_le_mul_of_nonneg_left ha hl.le
    have h₂ := mul_le_mul_of_nonneg_left hu (hk 1).le
    unfold l at *
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left ((h 6).bound x hx) (mul_pos hl (hk 0)).le,
      mul_nonneg (mul_pos hp (hk 1)).le (h 0).pos]
  have ht := hy.2 2
  norm_num [envz_field] at ht
  have hj : y 1 * l = d * (y 1 + y 2) := by
    unfold l d
    linarith only [ht]
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left hw (hy.1 1).le,
    congrArg (fun t => t * ((k 0 + m) * M 0 - k 0 * M 6)) hj]


/-- Replace the nucleotide ordering by donor speed control. -/
theorem input_stock (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hmin : ∀ x ∈ S, 0.8 * y 4 ≤ x 4)
    (hz : 0.92 * E ≤ y 1 + y 2)
    {σ : ℝ} (hσ : 1 ≤ σ) (hl : 9 * y 7 * σ ≤ y 1 + y 2)
    {V : ℝ} (hv : 0 ≤ V) (hv₀ : ∀ x ∈ S, |x 4 - y 4| ≤ V)
    (hw : E * V / y 4 ≤ 0.49 * σ * M 6 +
      0.043 * (M 3 + E * V / y 4)) :
    (y 1 + y 2) * (M 0 - M 6) ≤ 9 * y 0 * σ * M 6 := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hs : 11 * (y 0 + y 7) ≤ y 1 + y 2 := by linarith only [he,hz,hy.1 3,hy.1 5,hy.1 0,hy.1 7]
  have h₀ := hy.2 0
  have h₇ := hy.2 7
  norm_num [envz_field] at h₀ h₇
  have hi : k 1 * y 1 = (k 0 + m) * y 0 + m * y 7 := by linarith only [h₀,h₇]
  have hb : 11 * k 1 * y 1 ≤ (k 0 + m) * (y 1 + y 2) := by
    linarith only [hi,mul_le_mul_of_nonneg_left hs (add_pos (hk 0) hm).le,mul_pos (hk 0) (hy.1 7)]
  obtain ⟨D,hD,hd,hS₁,hS₂⟩ := joint_speed hk hm hy hS h hmin hz hv hv₀
  have hn := lag_release hk hm hy hS h hD hd
  have hX : 11 * (M 0 - M 6) ≤ M 3 + D := by
    apply le_of_mul_le_mul_left _ (mul_pos (add_pos (hk 0) hm) (add_pos (hy.1 1) (hy.1 2)))
    linarith only [hn,mul_le_mul_of_nonneg_right hb (add_nonneg (h 3).pos hD),
      mul_nonneg (mul_pos hm (add_pos (hy.1 1) (hy.1 2))).le (h 6).pos]
  have hU : M 3 + D ≤ 9 * σ * M 6 := by
    linarith only [hX,hw,hS₁,hS₂,mul_le_mul_of_nonneg_right hσ (h 6).pos,(h 6).pos]
  apply le_of_mul_le_mul_left _ (add_pos (hk 0) hm)
  linarith only [hn,mul_le_mul_of_nonneg_left hU (mul_pos (hk 1) (hy.1 1)).le,
    congrArg (fun t => t * σ * M 6) hi,mul_le_mul_of_nonneg_right hl (mul_nonneg hm.le (h 6).pos)]

/-- Separate triangle comparison for the regulator input. -/
theorem lag_stock (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hmin : ∀ x ∈ S, 0.8 * y 4 ≤ x 4)
    (hz : 0.92 * E ≤ y 1 + y 2) (hr : E ≤ 0.043 * y 4)
    {σ : ℝ} (hσ : 1 ≤ σ) (hl : 9 * y 7 * σ ≤ y 1 + y 2)
    (hv : E * M 4 ≤ 0.49 * y 4 * σ * M 6) :
    (y 1 + y 2) * (M 0 - M 6) ≤ 9 * y 0 * σ * M 6 := by
  have hw : E * (M 4 + M 5) / y 4 ≤ 0.49 * σ * M 6 + 0.043 * M 5 := by
    rw [div_le_iff₀ (hy.1 4)]
    linarith only [hv,mul_le_mul_of_nonneg_right hr (h 5).pos]
  have hc := (cycle_split hk hm hy hS h).1
  apply input_stock hk hm hy hS h hmin hz hσ hl (add_nonneg (h 4).pos (h 5).pos) _
    (by linarith only [hw,hc])
  intro x hx
  have h₁ : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  have h₂ : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hs : x 4 - y 4 = -(obs y 4 x + obs y 5 x) := by
    norm_num [obs,Filters.read]
    linarith only [h₁,h₂]
  rw [hs,abs_neg]
  exact (abs_add_le _ _).trans (add_le_add ((h 4).bound x hx) ((h 5).bound x hx))

end LeanTheory.CRN.Design.Critical.Driven
