/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZLiftedTransfer

/-! # Global stability uniformly in sensor abundance and catalytic removal -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Lifted

open Phase Sensor Filters Damping Driven Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {T : Set Point} {y : State}

theorem return_peak (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    {M : Row → ℝ} (h : ∀ i, Peak T (row k 0 y i) (M i))
    {U : Filters.Index → ℝ} (hu : ∀ i, Peak (Prod.fst '' T) (obs y i) (U i)) :
    m * M 5 + k 9 * (M 5 - k 10 * M 5 / (k 10 + m)) ≤
      k 8 * R * U 0 + k 8 * y 0 * (M 3 - M 5) := by
  obtain ⟨p,hp,he⟩ := (h 5).attained
  obtain ⟨g,hg,hc,hd⟩ := hT.lift p hp
  have h₁ := hd 0
  rw [hg] at h₁
  have hz := stationary (u := row k 0 y 5)
    (du := fun z => motion k m 0 y z.1 (fun j => row k 0 y j z) z.2 5)
    hp (fun z hz => ((h 5).bound z hz).trans he.ge) g hg hc (row_deriv hk hm hy hT hp h₁ 0 5)
  have hid : (row k 0 y 1 p - row k 0 y 0 p) / Sensor.ratio k = obs y 0 p.1 := by
    have hα : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
      (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
    rw [div_eq_iff hα.ne']
    norm_num [row,weight,value,changeRows,mul_comm]
  norm_num [motion,hid] at hz
  have hx : p.1 ∈ Prod.fst '' T := ⟨_,hp,rfl⟩
  have hr : p.1 6 ≤ R := by
    have ht : p.1 4 + p.1 5 + p.1 6 + p.1 7 = R := congrFun (hT.base.totals p.1 hx) 1
    linarith only [ht,hT.base.nonneg _ hx 4,hT.base.nonneg _ hx 5,hT.base.nonneg _ hx 7]
  have hr' := mul_le_mul_of_nonneg_left hr (mul_nonneg (hk 8).le (hu 0).pos)
  have hR := mul_nonneg (hk 8).le (hT.base.nonneg _ hx 6)
  have hY := mul_pos (hk 8) (hy.1 0)
  have hb := abs_le.mp (filter_bound hk hm hT h p hp)
  have ht := filter_le hk hm (h 5).pos
  have hu₀ := abs_le.mp ((hu 0).bound _ hx)
  have hv := abs_le.mp ((h 3).bound p hp)
  rcases le_total 0 (row k 0 y 5 p) with hs|hs
  · rw [abs_of_nonneg hs] at he
    rw [he] at hz
    linarith only [hz,hr',mul_le_mul_of_nonneg_left hu₀.2 hR,
      mul_le_mul_of_nonneg_left hv.2 hY.le,mul_le_mul_of_nonneg_left hb.2 (hk 9).le,
      mul_le_mul_of_nonneg_left (hb.2.trans ht) hR]
  rw [abs_of_nonpos hs,neg_eq_iff_eq_neg] at he
  rw [he] at hz
  linarith only [hz,hr',mul_le_mul_of_nonneg_left hu₀.1 hR,
    mul_le_mul_of_nonneg_left hv.1 hY.le,mul_le_mul_of_nonneg_left hb.1 (hk 9).le,
    mul_le_mul_of_nonneg_left ((neg_le_neg ht).trans hb.1) hR]

/-- Dissociation improves the uniform condition through the filtered peak. -/
theorem filtered_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hsmall : (2 * m + 6 * k 1) * k 8 * R * (k 10 + m) <
      m ^ 2 * (k 9 + k 10 + m)) : Global k m E R := by
  obtain ⟨y,hy⟩ := Growth.equilibrium_exists hk hm hE hR
  apply global_of_attractor hk hm hE hR y hy
  intro S hS _ w hw
  obtain ⟨T,hT,hw'⟩ := bundle_exists hm y hS hw
  obtain ⟨p,hp,rfl⟩ := hw'
  have hx : p.1 ∈ Prod.fst '' T := ⟨_,hp,rfl⟩
  obtain ⟨M,h⟩ := row_peaks hT ⟨p,hp⟩ 0
  obtain ⟨U,hu⟩ := peaks hT.base ⟨_,hx⟩ y
  have hz : M 5 = 0 := by
    by_contra hn
    have hpos := lt_of_le_of_ne (h 5).pos (Ne.symm hn)
    have hs := add_pos (hk 10) hm
    have hid := div_mul_cancel₀ (k 10 * M 5) hs.ne'
    linarith only [mul_lt_mul_of_pos_right hsmall hpos,
      mul_le_mul_of_nonneg_left (return_peak hk hm hy hT h hu) (mul_pos hm hs).le,
      mul_le_mul_of_nonneg_left (stock hk hm hy hT h hu) (mul_pos (mul_pos (hk 8) hR) hs).le,
      mul_le_mul_of_nonneg_left (pool hk hm hR hy hT h) (mul_pos (hk 8) hs).le,
      congrArg (fun z => m * k 9 * z) hid]
  obtain ⟨ha,hz',ht,hv,hd⟩ := unshifted hk hm hy hT h hz.le (by simp [hz])
  simp only [hz,mul_zero,add_zero] at ha
  have he := filter_bound hk hm hT h p hp
  simp only [hz,mul_zero,zero_div,abs_nonpos_iff] at he
  apply Driven.recover hk hm hy hT.base hx
  intro i
  have hb := (h i).bound p hp
  simp only [row,he,mul_zero,add_zero] at hb
  apply abs_nonpos_iff.mp
  apply hb.trans
  fin_cases i <;> norm_num <;> first | assumption | exact hz.le

/-- Only the ADP binding and removal association rates enter the criterion. -/
theorem uniform_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hR : 0 < R)
    (hsmall : (2 * m + 6 * k 1) * k 8 * R ≤ m ^ 2) :
    ∀ E, 0 < E → Global k m E R := by
  intro E hE
  apply filtered_global hk hm hE hR
  linarith only [mul_le_mul_of_nonneg_right hsmall (add_pos (hk 10) hm).le,
    mul_pos (sq_pos_of_pos hm) (hk 9)]

end LeanTheory.CRN.Design.Critical.Lifted
