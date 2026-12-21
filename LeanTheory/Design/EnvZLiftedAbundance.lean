/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZLiftedTilt

/-! # Global stability from a single association rate -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Lifted

open Phase Sensor Filters Damping Driven Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {T : Set Point} {y : State}

/-- Fast transit with excess sensor forces one of two free sensor pools
to be appreciable at equilibrium. -/
theorem abundant (hk : ∀ i, 0 < k i) (hm : 0 < m) (hr : 0 < R)
    (hy : Growth.PositiveSteady k m E R y) (hs : k 8 * R ≤ m)
    (ht : 6 * m * transit k R ≤ 1) (he : R ≤ E) :
    R ≤ 6 * y 0 ∨ R ≤ 6 * y 3 := by
  by_contra! hn
  have h₂ := hy.2 2
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  have h₆ := hy.2 6
  have h₇ := hy.2 7
  norm_num [envz_field] at h₂ h₃ h₅ h₆ h₇
  have hR : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hE : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hh : 6 * (k 10 * y 7 + m * y 7) ≤ m * R := by
    have hv : y 6 ≤ R := by linarith only [hR,hy.1 4,hy.1 5,hy.1 7]
    linarith only [h₇,mul_pos (hk 9) (hy.1 7),mul_lt_mul_of_pos_left hn.1 hm,
      mul_le_mul_of_nonneg_right hs (hy.1 0).le,
      mul_le_mul_of_nonneg_left hv (mul_pos (hk 8) (hy.1 0)).le]
  have hc : k 7 * y 5 ≤ 2 * m * R := by
    linarith only [hh,h₆,h₇,congrArg (fun z => m * z) hR,mul_pos hm (hy.1 4),
      mul_pos hm (hy.1 5),mul_pos hm (hy.1 7),mul_pos hm hr]
  have hf : 3 * (k 4 * y 2) ≤ 4 * m * R := by
    linarith only [hh,h₃,h₅,h₆,h₇,congrArg (fun z => m * z) hR,mul_pos hm (hy.1 4),
      mul_pos hm (hy.1 7),mul_lt_mul_of_pos_left hn.2 hm]
  have hd := add_pos (hk 3) (hk 4)
  have hq : 0 < productive k := div_pos (mul_pos (hk 2) (hk 4)) hd
  have hu : 6 * m * (1 / productive k + 1 / k 4 + 1 / k 7) ≤ 1 := by
    unfold transit transferTime at ht
    linarith only [ht,mul_pos hm (div_pos (add_pos zero_lt_one (div_pos (hk 6) (hk 7)))
      (mul_pos (hk 5) hr))]
  have h₄ : 6 * m ≤ k 4 := by
    have hv : 6 * m * (1 / k 4) ≤ 1 := by
      linarith only [hu,mul_pos hm (one_div_pos.mpr hq),mul_pos hm (one_div_pos.mpr (hk 7))]
    rw [← mul_div_assoc,div_le_iff₀ (hk 4)] at hv
    simpa using hv
  have hz : productive k * y 1 ≤ k 4 * y 2 + m * y 2 := by
    unfold productive
    rw [div_mul_eq_mul_div,div_le_iff₀ hd]
    linarith only [congrArg (fun z => k 4 * z) h₂,mul_pos (mul_pos hm (hk 3)) (hy.1 2)]
  have bound (a b : ℝ) (ha : 0 < a) (hb : a * b ≤ 2 * m * R) :
      b ≤ 2 * m * R * (1 / a) := by
    rw [← mul_div_assoc,le_div_iff₀ ha]
    linarith only [hb]
  have h₁ := bound _ _ hq (show productive k * y 1 ≤ 2 * m * R by
    linarith only [hz,hf,mul_le_mul_of_nonneg_right h₄ (hy.1 2).le,mul_pos hm hr])
  have ht' := bound _ _ (hk 4) (show k 4 * y 2 ≤ 2 * m * R by
    linarith only [hf,mul_pos hm hr])
  apply absurd (mul_le_mul_of_nonneg_left he hm.le)
  have hx : y 1 + y 2 + y 5 ≤ R / 3 := by
    linarith only [h₁,ht',bound _ _ (hk 7) hc,mul_le_mul_of_nonneg_right hu hr.le]
  linarith only [mul_lt_mul_of_pos_left hn.1 hm,mul_lt_mul_of_pos_left hn.2 hm,
    congrArg (fun z => m * z) hE,hh,mul_pos (hk 10) (hy.1 7),
    mul_le_mul_of_nonneg_left hx hm.le,mul_pos hm hr]

theorem phosphorylated_pool (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    {M : Row → ℝ} (h : ∀ i, Peak T (row k 0 y i) (M i))
    (hr : 0 < R) :
    y 3 * (M 3 - M 5) ≤ 2 * R * M 5 := by
  have hn := mul_nonneg (mul_pos (show (0:ℝ) < 2 by norm_num) hr).le (h 5).pos
  have ho := oriented_row hk hm hy hT h (filter_bound hk hm hT h)
  by_contra! hbad
  have hpos : M 5 < M 3 := sub_pos.mp
    (pos_of_mul_pos_right (hn.trans_lt hbad) (hy.1 3).le)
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
    have hq : 0 < productive k := div_pos (mul_pos (hk 2) (hk 4)) (add_pos (hk 3) (hk 4))
    have ht : M 2 ≤ M 3 + 2 * M 5 := by
      linarith only [upstream hk hm hy hT h,mul_nonneg (mul_pos hm
        (add_pos (one_div_pos.mpr hq) (one_div_pos.mpr (hk 4)))).le (h 2).pos]
    linarith only [mul_le_mul_of_nonneg_left ((hu 2).2.trans ht) hr.le,
      mul_le_mul_of_nonneg_left h' hr.le,hbad,mul_le_mul_of_nonneg_left h' (hy.1 3).le]
  linarith only [he,mul_pos hm (((h 5).pos.trans_lt hpos).trans_le h'),
    mul_le_mul_of_nonneg_left h₂ (hk 5).le,
    mul_le_mul_of_nonneg_left ((hu 3).2.trans h') (hk 6).le,
    mul_le_mul_of_nonneg_left (he₂.trans (filter_le hk hm (h 5).pos)) (mul_pos (hk 5) (hy.1 3)).le]


variable {M : Row → ℝ}

theorem abundant_stock (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    (h : ∀ i, Peak T (row k 0 y i) (M i)) (hr : 0 < R)
    (hs : 2 * k 8 * R ≤ m) (ha : R ≤ 6 * y 0 ∨ R ≤ 6 * y 3)
    {U : Filters.Index → ℝ} (hu : ∀ i, Peak (Prod.fst '' T) (obs y i) (U i)) :
    U 0 ≤ 58 * M 5 := by
  have hv : M 3 ≤ 13 * M 5 := by
    rcases le_total (M 3) (M 5) with hl|hl
    · linarith only [hl,(h 5).pos]
    apply le_of_mul_le_mul_left _ hr
    rcases ha with ha|ha
    · linarith only [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hl),
        weighted_pool hk hm hy hT h hs hr]
    linarith only [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hl),
      phosphorylated_pool hk hm hy hT h hr]
  have hq : 0 < productive k := div_pos (mul_pos (hk 2) (hk 4)) (add_pos (hk 3) (hk 4))
  have ht' : M 2 ≤ 15 * M 5 := by
    linarith only [hv,upstream hk hm hy hT h,mul_nonneg (mul_pos hm
      (add_pos (one_div_pos.mpr hq) (one_div_pos.mpr (hk 4)))).le (h 2).pos]
  have h₅ := (h 5).pos
  have h₃ : U 3 ≤ 28 * M 5 := by
    obtain ⟨_,⟨p,hp,rfl⟩,he⟩ := (hu 3).attained
    have hid : obs y 3 p.1 = row k 0 y 2 p - row k 0 y 3 p := by
      norm_num [row,weight,value,changeRows]
    rw [← he,hid]
    exact (abs_sub _ _).trans (by
      linarith only [((h 2).bound p hp).trans ht',
        ((h 3).bound p hp).trans hv])
  have h₆ : U 6 ≤ 2 * M 5 := by
    obtain ⟨_,⟨p,hp,rfl⟩,he⟩ := (hu 6).attained
    have hid : obs y 6 p.1 = row k 0 y 5 p - p.2 := by
      norm_num [row,weight,value,changeRows]
    rw [← he,hid]
    exact (abs_sub _ _).trans (by
      linarith only [(h 5).bound p hp,
        (filter_bound hk hm hT h p hp).trans (filter_le hk hm h₅)])
  linarith only [nucleotide_stock hk hm hy hT.base hu,h₆,h₃]


/-- Uniform over all other positive kinetic constants and all sensor totals. -/
theorem single_rate_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hR : 0 < R)
    (hr : 64 * k 8 * R ≤ m) : ∀ E, 0 < E → Global k m E R := by
  intro E hE
  have hkr := mul_pos (hk 8) hR
  rcases le_total (2 * k 0 * Sensor.ratio k) m with ha|ha
  · exact binding_global hk hm hR (by linarith only [hr,hkr]) (Or.inr ha) E hE
  rcases le_total E R with he|hex
  · exact Copy.Center.tilted_global hk hm hE hR
      (by linarith only [hr,mul_le_mul_of_nonneg_left he (hk 8).le]) hr ha
  rcases le_total 1 (6 * m * transit k R) with ht|ht
  · exact transit_global hk hm hR (c := 12) (by norm_num) (by linarith only [ht])
      (Or.inl (by linarith only [hr,hkr])) E hE
  have hs : 2 * k 8 * R ≤ m := by linarith only [hr,hkr]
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
    have hx' := return_peak hk hm hy hT h hu
    have hl : k 10 * M 5 / (k 10 + m) < M 5 := by
      rw [div_lt_iff₀ (add_pos (hk 10) hm)]
      linarith only [mul_pos hm hpos]
    have he : m * M 5 < k 8 * R * U 0 + k 8 * y 0 * (M 3 - M 5) :=
      lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (hk 9) (sub_pos.mpr hl))) hx'
    have hb := abundant hk hm hR hy (by linarith only [hr,hkr]) ht hex
    have h₀ := abundant_stock hk hm hy hT h hR hs hb hu
    have hv := weighted_pool hk hm hy hT h hs hR
    linarith only [he,mul_le_mul_of_nonneg_left h₀ hkr.le,
      mul_le_mul_of_nonneg_left hv (hk 8).le,mul_le_mul_of_nonneg_right hr hpos.le,
      mul_pos hkr hpos]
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

end LeanTheory.CRN.Design.Critical.Lifted
