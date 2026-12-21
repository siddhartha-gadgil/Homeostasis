/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZLiftedNucleotide

/-! # Bounding phosphate delivery by the equilibrium regulator flux -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Lifted

open Phase Sensor Filters Damping Driven Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {T : Set Point} {y : State}

theorem release_flat (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    {M : Row → ℝ} (h : ∀ i, Peak T (row k 0 y i) (M i)) {c : ℝ}
    (hc : M 5 ≤ c) (hs : 2 * k 0 * Sensor.ratio k * M 5 ≤ m * c) :
    M 0 ≤ c ∧ M 1 ≤ c ∧ M 2 ≤ c ∧ M 3 ≤ c ∧ M 4 ≤ c := by
  let L := max (max (M 0) (M 1)) (max (M 2) (max (M 3) (M 4)))
  have hL : L ≤ L := le_rfl
  conv_lhs at hL => unfold L
  simp only [max_le_iff] at hL
  obtain ⟨⟨h₀,h₁⟩,h₂,h₃,h₄⟩ := hL
  have ho := oriented_row hk hm hy hT h (filter_bound hk hm hT h)
  have hl : L ≤ c := by
    by_contra! hp
    have he := mul_lt_mul_of_pos_left hp hm
    have hlp := mul_pos hm (lt_of_le_of_lt ((h 5).pos.trans hc) hp)
    have hlt : L < L := by
      change max _ _ < L
      simp only [max_lt_iff]
      refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
      · obtain ⟨_,_,u,e,hu,_,he₂,hi,heq⟩ := ho 0
        norm_num [motion,hi] at heq
        have hα : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
          (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
        apply lt_of_mul_lt_mul_left _ (add_pos (hk 0) hm).le
        linarith only [he,hs,heq,mul_le_mul_of_nonneg_left ((hu 1).2.trans h₁) (hk 0).le,
          mul_le_mul_of_nonneg_left (hu 5).1 (mul_pos (hk 0) hα).le,
          mul_le_mul_of_nonneg_left (he₂.trans (filter_le hk hm (h 5).pos)) (mul_pos (hk 0) hα).le]
      · obtain ⟨_,_,u,_,hu,_,_,hi,heq⟩ := ho 1
        norm_num [motion,hi] at heq
        have hD := div_pos (mul_pos (hk 2) (hk 3)) (add_pos (hk 3) (hk 4))
        have hq : 0 < productive k := div_pos (mul_pos (hk 2) (hk 4)) (add_pos (hk 3) (hk 4))
        apply lt_of_mul_lt_mul_left _ (add_pos (add_pos (add_pos (hk 1) hD) hq) hm).le
        linarith only [hlp,heq,mul_le_mul_of_nonneg_left ((hu 0).2.trans h₀) (hk 1).le,
          mul_le_mul_of_nonneg_left ((hu 2).2.trans h₂) hD.le,
          mul_le_mul_of_nonneg_left ((hu 3).2.trans h₃) hq.le]
      · obtain ⟨_,_,u,_,hu,_,_,hi,heq⟩ := ho 2
        norm_num [motion,hi] at heq
        apply lt_of_mul_lt_mul_left _ (add_pos (add_pos (hk 3) (hk 4)) hm).le
        linarith only [hlp,heq,mul_le_mul_of_nonneg_left ((hu 1).2.trans h₁)
          (add_pos (hk 3) (hk 4)).le]
      · obtain ⟨_,_,u,_,hu,_,_,hi,heq⟩ := ho 3
        norm_num [motion,hi] at heq
        apply lt_of_mul_lt_mul_left _ (add_pos (hk 7) hm).le
        linarith only [hlp,heq,mul_le_mul_of_nonneg_left ((hu 4).2.trans h₄) (hk 7).le]
      · obtain ⟨x,hx,u,e,hu,_,he₂,hi,heq⟩ := ho 4
        norm_num [motion,hi] at heq
        have hg := mul_nonneg (hk 5).le (hT.base.nonneg x hx 4)
        have hj := mul_pos (hk 5) (hy.1 3)
        have heb : e ≤ L := he₂.trans ((filter_le hk hm (h 5).pos).trans (hc.trans hp.le))
        apply lt_of_mul_lt_mul_left _ (add_pos (add_pos (add_pos_of_nonneg_of_pos hg hj)
          (hk 6)) hm).le
        linarith only [hlp,heq,mul_le_mul_of_nonneg_left heb hj.le,
          mul_le_mul_of_nonneg_left ((hu 2).2.trans h₂) hg,
          mul_le_mul_of_nonneg_left ((hu 3).2.trans h₃) (hk 6).le]
    exact lt_irrefl _ hlt
  exact ⟨h₀.trans hl,h₁.trans hl,h₂.trans hl,h₃.trans hl,h₄.trans hl⟩

/-- ATP delivery at equilibrium is paid for by dilution and catalytic
removal. In turn, removal cannot exceed association with free OmpR-P. -/
theorem equilibrium_delivery (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hs : 2 * k 8 * R ≤ m) :
    2 * k 0 * Sensor.ratio k * (k 3 + k 4) * y 0 ≤
      (k 3 + k 4 + m) * m * (y 0 + 2 * (R + y 3)) := by
  have h₀ := hy.2 0
  have h₂ := hy.2 2
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  have h₆ := hy.2 6
  have h₇ := hy.2 7
  norm_num [envz_field] at h₀ h₂ h₃ h₅ h₆ h₇
  have ha : k 0 * y 0 ≤ k 1 * y 1 := by
    linarith only [h₀,h₇,mul_pos hm (hy.1 0),mul_pos hm (hy.1 7)]
  have hR : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hh : 2 * k 10 * y 7 ≤ m * y 0 := by
    have hv : y 6 ≤ R := by linarith only [hR,hy.1 4,hy.1 5,hy.1 7]
    linarith only [h₇,mul_pos (hk 9) (hy.1 7),mul_pos hm (hy.1 7),
      mul_le_mul_of_nonneg_right hs (hy.1 0).le,
      mul_le_mul_of_nonneg_left hv (mul_pos (hk 8) (hy.1 0)).le]
  have ht : 2 * k 4 * y 2 ≤ m * (y 0 + 2 * (R + y 3)) := by
    linarith only [hh,h₃,h₅,h₆,h₇,congrArg (fun z => m * z) hR,mul_pos hm (hy.1 4)]
  have hd := add_pos (hk 3) (hk 4)
  have hid : k 1 * Sensor.ratio k * (k 3 + k 4) = k 2 * k 4 := by
    rw [Driven.supply hk]
    exact div_mul_cancel₀ _ hd.ne'
  apply le_of_mul_le_mul_left _ (hk 1)
  linarith only [congrArg (fun z => z * k 0 * y 0) hid,
    mul_le_mul_of_nonneg_left ha (mul_pos (hk 2) (hk 4)).le,
    congrArg (fun z => k 1 * k 4 * z) h₂,
    mul_le_mul_of_nonneg_left ht (mul_pos (hk 1) (add_pos hd hm)).le]

theorem weighted_atp (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    {M : Row → ℝ} (h : ∀ i, Peak T (row k 0 y i) (M i))
    (hs : 2 * k 8 * R ≤ m) (hr : 0 < R) :
    y 0 * (M 2 - M 5) ≤ 2 * (R + y 3) * M 5 := by
  rcases le_total (2 * k 0 * Sensor.ratio k * M 5) (m * M 5) with hq|hq
  · have ht := (release_flat hk hm hy hT h le_rfl hq).2.2.1
    exact (mul_nonpos_of_nonneg_of_nonpos (hy.1 0).le (sub_nonpos.mpr ht)).trans
      (mul_nonneg (mul_pos (by norm_num) (add_pos hr (hy.1 3))).le (h 5).pos)
  let c := 2 * k 0 * Sensor.ratio k * M 5 / m
  have hc : m * c = 2 * k 0 * Sensor.ratio k * M 5 := mul_div_cancel₀ _ hm.ne'
  have hc' := le_of_mul_le_mul_left (hq.trans_eq hc.symm) hm
  have hz := (release_flat hk hm hy hT h hc' hc.ge).2.1
  obtain ⟨_,_,u,_,hu,_,_,hi,he⟩ :=
    oriented_row hk hm hy hT h (filter_bound hk hm hT h) 2
  norm_num [motion,hi] at he
  have hd := add_pos (hk 3) (hk 4)
  apply le_of_mul_le_mul_left _ (mul_pos (add_pos hd hm) hm)
  linarith only [mul_le_mul_of_nonneg_right (equilibrium_delivery hk hm hy hs) (h 5).pos,
    congrArg (fun z => m * y 0 * z) he,congrArg (fun z => (k 3 + k 4) * y 0 * z) hc,
    mul_le_mul_of_nonneg_left ((hu 1).2.trans hz) (mul_pos (mul_pos hm (hy.1 0)) hd).le]


theorem weighted_pool (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    {M : Row → ℝ} (h : ∀ i, Peak T (row k 0 y i) (M i))
    (hs : 2 * k 8 * R ≤ m) (hr : 0 < R) :
    y 0 * (M 3 - M 5) ≤ 2 * R * M 5 := by
  have hn := mul_nonneg (mul_pos (show (0:ℝ) < 2 by norm_num) hr).le (h 5).pos
  have ho := oriented_row hk hm hy hT h (filter_bound hk hm hT h)
  by_contra! hbad
  have hpos : M 5 < M 3 := sub_pos.mp
    (pos_of_mul_pos_right (hn.trans_lt hbad) (hy.1 0).le)
  have h' : M 3 ≤ M 4 := by
    obtain ⟨_,_,u,_,hu,_,_,hi,he⟩ := ho 3
    norm_num [motion,hi] at he
    apply le_of_mul_le_mul_left _ (hk 7)
    linarith only [he,mul_nonneg hm.le (h 3).pos,mul_le_mul_of_nonneg_left (hu 4).2 (hk 7).le]
  obtain ⟨x,hx,u,e,hu,_,he₂,hi,he⟩ := ho 4
  norm_num [motion,hi] at he
  have h₀ : 0 ≤ x 4 := hT.base.nonneg x hx 4
  have h₁ : x 4 ≤ R := by
    have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun (hT.base.totals x hx) 1
    linarith only [ht,hT.base.nonneg x hx 5,hT.base.nonneg x hx 6,hT.base.nonneg x hx 7]
  have h₂ : x 4 * (u 2 - M 4) ≤ y 3 * (M 4 - M 5) := by
    rcases le_total (u 2) (M 4) with hle|hle
    · exact (mul_nonpos_of_nonneg_of_nonpos h₀ (sub_nonpos.mpr hle)).trans
        (mul_nonneg (hy.1 3).le (sub_nonneg.mpr (hpos.le.trans h')))
    apply (mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hle)).trans
    apply le_of_mul_le_mul_left _ (hy.1 0)
    have hp := add_pos hr (hy.1 3)
    linarith only [mul_le_mul_of_nonneg_left (weighted_atp hk hm hy hT h hs hr) hr.le,
      mul_lt_mul_of_pos_left hbad hp,mul_le_mul_of_nonneg_left h' (mul_pos hp (hy.1 0)).le,
      mul_le_mul_of_nonneg_left (hu 2).2 (mul_pos hr (hy.1 0)).le]
  linarith only [he,mul_pos hm (((h 5).pos.trans_lt hpos).trans_le h'),
    mul_le_mul_of_nonneg_left h₂ (hk 5).le,
    mul_le_mul_of_nonneg_left ((hu 3).2.trans h') (hk 6).le,
    mul_le_mul_of_nonneg_left (he₂.trans (filter_le hk hm (h 5).pos)) (mul_pos (hk 5) (hy.1 3)).le]

end LeanTheory.CRN.Design.Critical.Lifted
