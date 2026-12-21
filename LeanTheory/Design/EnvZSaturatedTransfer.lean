/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenCapture

/-! # Saturation of the transfer response by phosphorylated sensor -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {S : Set State} {y : State}

/-- Productive ATP capture after including growth loss of ATP-bound sensor. -/
def delivered (k : Fin 11 → ℝ) (m : ℝ) := k 2 * k 4 / (k 3 + k 4 + m)

/-- Retain dilution in the ATP row. -/
theorem atp_peak (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    {M : Row → ℝ} (h : ∀ i, Peak S (value k y i) (M i)) :
    m * M 2 ≤ (delivered k m + k 10) * M 5 := by
  have hz := (comparison hk hm hy hS h (flat hk hm)).2.1
  obtain ⟨_,_,u,hu,hi,he⟩ := oriented_peak hk hm hy hS h 2
  norm_num [drift,hi] at he
  have hD := add_pos (hk 3) (hk 4)
  have hv : m * u 1 ≤ (productive k + k 10) * M 5 := by
    apply (mul_le_mul_of_nonneg_left ((hu 1).2.trans hz) hm.le).trans_eq
    rw [← mul_assoc,mul_div_cancel₀ _ hm.ne']
  have hprod : (k 3 + k 4) * productive k = (k 3 + k 4 + m) * delivered k m := by
    unfold productive delivered
    rw [mul_div_cancel₀ _ hD.ne',mul_div_cancel₀ _ (add_pos hD hm).ne']
  apply le_of_mul_le_mul_left _ (add_pos hD hm)
  linarith only [congrArg (fun z => m * z) he,mul_le_mul_of_nonneg_left hv hD.le,
    mul_le_mul_of_nonneg_left (hu 5).1 (mul_pos hm (hk 10)).le,
    congrArg (fun z => z * M 5) hprod]

/-- The larger of the two regulator displacements inherits only the
fraction R/(R+p*) of the ATP contribution. -/
theorem transfer_peak (hk : ∀ i, 0 < k i) (hm : 0 < m) (hr : 0 < R)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    {M : Row → ℝ} (h : ∀ i, Peak S (value k y i) (M i)) :
    m * max (M 3) (M 4) ≤ (delivered k m * R / (R + y 3) + k 10) * M 5 := by
  have hp := add_pos hr (hy.1 3)
  have hq : 0 < delivered k m := div_pos (mul_pos (hk 2) (hk 4))
    (add_pos (add_pos (hk 3) (hk 4)) hm)
  have hn := mul_nonneg (div_pos (mul_pos hq hr) hp).le (h 5).pos
  rcases le_total (M 4) (M 3) with h'|h'
  · rw [max_eq_left h']
    obtain ⟨_,_,u,hu,hi,he⟩ := oriented_peak hk hm hy hS h 3
    norm_num [drift,hi] at he
    linarith only [he,hn,mul_le_mul_of_nonneg_left ((hu 4).2.trans h') (hk 7).le,
      mul_le_mul_of_nonneg_left (hu 5).1 (hk 10).le]
  rw [max_eq_right h']
  by_contra! hbad
  obtain ⟨x,hx,u,hu,hi,he⟩ := oriented_peak hk hm hy hS h 4
  norm_num [drift,hi] at he
  have h₀ : 0 ≤ x 4 := hS.nonneg x hx 4
  have h₁ : x 4 ≤ R := by
    have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
    linarith only [ht,hS.nonneg x hx 5,hS.nonneg x hx 6,hS.nonneg x hx 7]
  have h₂ : x 4 * (u 2 - M 4) ≤ y 3 * M 4 := by
    rcases le_total (u 2) (M 4) with hle|hle
    · exact (mul_nonpos_of_nonneg_of_nonpos h₀ (sub_nonpos.mpr hle)).trans
        (mul_nonneg (hy.1 3).le (h 4).pos)
    apply (mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hle)).trans
    apply le_of_mul_le_mul_left _ hm
    have ht := (mul_le_mul_of_nonneg_left (hu 2).2 hm.le).trans (atp_peak hk hm hy hS h)
    have heq := div_mul_cancel₀ (delivered k m * R) hp.ne'
    linarith only [mul_le_mul_of_nonneg_left ht hr.le,mul_lt_mul_of_pos_left hbad hp,
      congrArg (fun z => z * M 5) heq,mul_nonneg (mul_pos (hy.1 3) (hk 10)).le (h 5).pos]
  linarith only [he,hbad,hn,mul_le_mul_of_nonneg_left h₂ (hk 5).le,
    mul_le_mul_of_nonneg_left ((hu 3).2.trans h') (hk 6).le,
    mul_le_mul_of_nonneg_left (hu 5).1 (hk 10).le]


/-- The growth-corrected supply times free EnvZ is the actual ATP flux.
Its saturated contribution is controlled by regulator abundance alone. -/
theorem saturated_cost (hk : ∀ i, 0 < k i) (hm : 0 < m) (hr : 0 < R)
    (hy : Growth.PositiveSteady k m E R y) :
    m * y 0 * (delivered k m * R / (R + y 3)) ≤ k 1 * R * (k 10 + m) := by
  have h₀ := hy.2 0
  have h₂ := hy.2 2
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  have h₆ := hy.2 6
  have h₇ := hy.2 7
  norm_num [envz_field] at h₀ h₂ h₃ h₅ h₆ h₇
  have ha : m * y 0 ≤ k 1 * y 1 := by
    linarith only [h₀,h₇,mul_pos (hk 0) (hy.1 0),mul_pos hm (hy.1 7)]
  have hd := add_pos (add_pos (hk 3) (hk 4)) hm
  have hq : 0 < delivered k m := div_pos (mul_pos (hk 2) (hk 4)) hd
  have ht : delivered k m * y 1 = k 4 * y 2 := by
    unfold delivered
    rw [div_mul_eq_mul_div,div_eq_iff hd.ne']
    linarith only [congrArg (fun z => k 4 * z) h₂]
  have hp : delivered k m * y 1 ≤ (k 10 + m) * (R + y 3) := by
    have hR : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
    have hh : y 7 ≤ R + y 3 := by linarith [hy.1 4,hy.1 5,hy.1 6,hy.1 3]
    linarith only [ht,h₃,h₅,h₆,h₇,mul_le_mul_of_nonneg_left hh (hk 10).le,
      congrArg (fun z => m * z) hR,mul_pos hm (hy.1 4)]
  rw [← mul_div_assoc,div_le_iff₀ (add_pos hr (hy.1 3))]
  linarith only [mul_le_mul_of_nonneg_left hp (mul_pos (hk 1) hr).le,
    mul_le_mul_of_nonneg_right ha (mul_pos hq hr).le]

/-- The only residual sensor dependence comes from catalytic removal
in excess of dilution. -/
theorem return_cost (hk : ∀ i, 0 < k i) (hm : 0 < m) (hr : 0 < R)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    {M : Row → ℝ} (h : ∀ i, Peak S (value k y i) (M i))
    {U : Filters.Index → ℝ} (hu : ∀ i, Peak S (obs y i) (U i)) :
    m^2 * y 0 * (U 4 - U 6) ≤
      k 1 * (R * (k 10 + m) + E * max 0 (k 10 - m)) * U 6 := by
  have hh : M 5 = U 6 := by
    obtain ⟨x,hx,he⟩ := (h 5).attained
    obtain ⟨w,hw,he'⟩ := (hu 6).attained
    exact le_antisymm (he.ge.trans ((hu 6).bound x hx)) (he'.ge.trans ((h 5).bound w hw))
  have hv : U 4 ≤ max (M 3) (M 4) := by
    obtain ⟨x,hx,he⟩ := (hu 4).attained
    exact (he.ge.trans ((h 3).bound x hx)).trans (le_max_left _ _)
  have H := (mul_le_mul_of_nonneg_left hv hm.le).trans (transfer_peak hk hm hr hy hS h)
  rw [hh] at H
  have h₀ := hy.2 0
  have h₇ := hy.2 7
  norm_num [envz_field] at h₀ h₇
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have ha : m * y 0 ≤ k 1 * E := by
    have hz : y 1 ≤ E := by linarith [hy.1 0,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
    linarith only [h₀,h₇,mul_pos (hk 0) (hy.1 0),mul_pos hm (hy.1 7),
      mul_le_mul_of_nonneg_left hz (hk 1).le]
  have hd := (mul_le_mul_of_nonneg_left (le_max_right 0 (k 10 - m))
    (mul_pos hm (hy.1 0)).le).trans (mul_le_mul_of_nonneg_right ha (le_max_left _ _))
  linarith only [mul_le_mul_of_nonneg_left H (mul_pos hm (hy.1 0)).le,
    mul_le_mul_of_nonneg_right (saturated_cost hk hm hr hy) (hu 6).pos,
    mul_le_mul_of_nonneg_right hd (hu 6).pos]

end LeanTheory.CRN.Design.Critical.Driven
