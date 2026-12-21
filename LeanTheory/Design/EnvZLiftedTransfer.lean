/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZLiftedBounds

/-! # Uniform transfer bound by shifting the ADP coordinate -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Lifted

open Phase Sensor Filters Damping Driven Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {T : Set Point} {y : State}

theorem shifted_atp (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    {M : Row → ℝ} (h : ∀ i, Peak T (row k (k 0 / k 10) y i) (M i)) :
    m * (M 2 - M 5) ≤ 2 * delivered k m * (k 0 / (k 10 + m) * M 5) := by
  let a := k 0 / (k 10 + m) * M 5
  have ha : 0 ≤ a := mul_nonneg (div_pos (hk 0) (add_pos (hk 10) hm)).le (h 5).pos
  let c := M 5 + productive k * (a + a) / m
  have hq : 0 < productive k := div_pos (mul_pos (hk 2) (hk 4)) (add_pos (hk 3) (hk 4))
  have hc : M 5 ≤ c := le_add_of_nonneg_right
    (div_nonneg (mul_nonneg hq.le (add_nonneg ha ha)) hm.le)
  have hc' : m * c = m * M 5 + productive k * (a + a) := by
    unfold c
    rw [mul_add,mul_div_cancel₀ _ hm.ne']
  have hb := compare_rows hk hm hy hT h ha hc (d := a)
    (by linarith only [hc',mul_nonneg hm.le (h 5).pos])
  have hz : M 1 ≤ c := by
    suffices M 0 ≤ c + Sensor.ratio k * a ∧ M 1 ≤ c ∧ M 2 ≤ c ∧ M 3 ≤ c ∧ M 4 ≤ c from
      this.2.1
    apply hb
    intro g e _ _ he₁ he₂
    have hid : k 0 / k 10 * (k 10 * M 5 / (k 10 + m)) = a := by
      unfold a
      have ht := hk 10
      have hs := add_pos ht hm
      field_simp
    have hp := div_pos (hk 0) (hk 10)
    rw [div_mul_cancel₀ _ (hk 10).ne',sub_self,zero_mul,add_zero,mul_assoc]
    constructor
    · exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left he₂ hp.le).trans_eq hid)
        (hk 0).le
    linarith only [hid,mul_le_mul_of_nonneg_left he₁ hp.le]
  obtain ⟨_,_,u,_,hu,_,_,hi,he⟩ :=
    oriented_row hk hm hy hT h (filter_bound hk hm hT h) 2
  norm_num [motion,hi] at he
  have hD := add_pos (hk 3) (hk 4)
  have hprod : (k 3 + k 4) * productive k = (k 3 + k 4 + m) * delivered k m := by
    unfold productive delivered
    rw [mul_div_cancel₀ _ hD.ne',mul_div_cancel₀ _ (add_pos hD hm).ne']
  apply le_of_mul_le_mul_left _ (add_pos hD hm)
  linarith only [congrArg (fun z => m * z) he,
    mul_le_mul_of_nonneg_left ((hu 1).2.trans hz) (mul_pos hm hD).le,
    congrArg (fun z => (k 3 + k 4) * z) hc',congrArg (fun z => z * a) hprod,
    mul_nonneg (sq_nonneg m) (h 5).pos]

theorem shifted_transfer (hk : ∀ i, 0 < k i) (hm : 0 < m) (hr : 0 < R)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    {M : Row → ℝ} (h : ∀ i, Peak T (row k (k 0 / k 10) y i) (M i)) :
    m * (M 3 - M 5) ≤ 2 * (delivered k m * R / (R + y 3)) * (k 0 / (k 10 + m) * M 5) := by
  have hp := add_pos hr (hy.1 3)
  have hq : 0 < delivered k m := div_pos (mul_pos (hk 2) (hk 4))
    (add_pos (add_pos (hk 3) (hk 4)) hm)
  have hn := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num)
    (div_pos (mul_pos hq hr) hp).le)
    (mul_nonneg (div_pos (hk 0) (add_pos (hk 10) hm)).le (h 5).pos)
  have ho := oriented_row hk hm hy hT h (filter_bound hk hm hT h)
  rcases le_total (M 4) (M 3) with h'|h'
  · obtain ⟨_,_,u,_,hu,_,_,hi,he⟩ := ho 3
    norm_num [motion,hi] at he
    linarith only [he,hn,mul_le_mul_of_nonneg_left ((hu 4).2.trans h') (hk 7).le,
      mul_nonneg hm.le (h 5).pos]
  by_contra! hbad
  obtain ⟨x,hx,u,e,hu,_,he₂,hi,he⟩ := ho 4
  norm_num [motion,hi] at he
  have h₀ : 0 ≤ x 4 := hT.base.nonneg x hx 4
  have h₁ : x 4 ≤ R := by
    have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun (hT.base.totals x hx) 1
    linarith only [ht,hT.base.nonneg x hx 5,hT.base.nonneg x hx 6,hT.base.nonneg x hx 7]
  have hpos : M 5 < M 4 := by
    apply lt_of_mul_lt_mul_left _ hm.le
    linarith only [hn,hbad,mul_le_mul_of_nonneg_left h' hm.le]
  have h₂ : x 4 * (u 2 - M 4) ≤ y 3 * (M 4 - M 5) := by
    rcases le_total (u 2) (M 4) with hle|hle
    · exact (mul_nonpos_of_nonneg_of_nonpos h₀ (sub_nonpos.mpr hle)).trans
        (mul_nonneg (hy.1 3).le (sub_nonneg.mpr hpos.le))
    apply (mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hle)).trans
    apply le_of_mul_le_mul_left _ hm
    have heq := div_mul_cancel₀ (delivered k m * R) hp.ne'
    linarith only [mul_le_mul_of_nonneg_left (shifted_atp hk hm hy hT h) hr.le,
      mul_lt_mul_of_pos_left hbad hp, mul_le_mul_of_nonneg_left h' (mul_pos hp hm).le,
      mul_le_mul_of_nonneg_left (hu 2).2 (mul_pos hm hr).le,
      congrArg (fun z => z * (k 0 / (k 10 + m) * M 5)) heq]
  linarith only [he,mul_pos hm (lt_of_le_of_lt (h 5).pos hpos),
    mul_le_mul_of_nonneg_left h₂ (hk 5).le,
    mul_le_mul_of_nonneg_left ((hu 3).2.trans h') (hk 6).le,
    mul_le_mul_of_nonneg_left (he₂.trans (filter_le hk hm (h 5).pos)) (mul_pos (hk 5) (hy.1 3)).le]

theorem shifted_cost (hk : ∀ i, 0 < k i) (hm : 0 < m) (hr : 0 < R)
    (hy : Growth.PositiveSteady k m E R y) :
    k 0 * y 0 * (delivered k m * R / (R + y 3)) ≤ k 1 * R * (k 10 + m) := by
  have h₀ := hy.2 0
  have h₂ := hy.2 2
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  have h₆ := hy.2 6
  have h₇ := hy.2 7
  norm_num [envz_field] at h₀ h₂ h₃ h₅ h₆ h₇
  have ha : k 0 * y 0 ≤ k 1 * y 1 := by
    linarith only [h₀,h₇,mul_pos hm (hy.1 0),mul_pos hm (hy.1 7)]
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


theorem pool (hk : ∀ i, 0 < k i) (hm : 0 < m) (hr : 0 < R)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    {M : Row → ℝ} (h : ∀ i, Peak T (row k 0 y i) (M i)) :
    m * y 0 * (M 3 - M 5) ≤ 2 * k 1 * R * M 5 := by
  obtain ⟨p,hp,_⟩ := (h 5).attained
  obtain ⟨V,hv⟩ := row_peaks hT ⟨p,hp⟩ (k 0 / k 10)
  have he (i : Row) (hi : i ≠ 0) : V i = M i := by
    obtain ⟨x,hx,hx'⟩ := (h i).attained
    obtain ⟨z,hz,hz'⟩ := (hv i).attained
    have h₁ := (hv i).bound x hx
    have h₂ := (h i).bound z hz
    simp only [row,weight,ite_eq_right hi] at h₁ h₂ hx' hz'
    exact le_antisymm (hz'.ge.trans h₂) (hx'.ge.trans h₁)
  have ht := shifted_transfer hk hm hr hy hT hv
  rw [he 3 (by norm_num),he 5 (by norm_num)] at ht
  have hs := add_pos (hk 10) hm
  apply le_of_mul_le_mul_left _ hs
  have hid := div_mul_cancel₀ (k 0) hs.ne'
  linarith only [mul_le_mul_of_nonneg_left ht (mul_pos hs (hy.1 0)).le,
    congrArg (fun z => z * y 0 * (delivered k m * R / (R + y 3)) * M 5) hid,
    mul_le_mul_of_nonneg_right (shifted_cost hk hm hr hy) (h 5).pos]

end LeanTheory.CRN.Design.Critical.Lifted
