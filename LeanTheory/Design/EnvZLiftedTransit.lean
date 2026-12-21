/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZLiftedBinding

/-! # Residence times along the phosphorylation and transfer path -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Lifted

open Phase Sensor Filters Damping Driven Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {T : Set Point} {y : State}

variable {M : Row → ℝ}

/-- Dilution loss in the first three rows gives an additive time
budget for the ATP and transfer rows. -/
theorem upstream (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    (h : ∀ i, Peak T (row k 0 y i) (M i)) :
    M 2 + m * (1 / productive k + 1 / k 4) * M 2 ≤ M 3 + 2 * M 5 := by
  have ho := oriented_row hk hm hy hT h (filter_bound hk hm hT h)
  have hα : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
    (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
  have h₀ : M 0 ≤ M 1 + 2 * Sensor.ratio k * M 5 := by
    obtain ⟨_,_,u,e,hu,_,he₂,hi,heq⟩ := ho 0
    norm_num [motion,hi] at heq
    apply le_of_mul_le_mul_left _ (hk 0)
    linarith only [heq,mul_nonneg hm.le (h 0).pos,
      mul_le_mul_of_nonneg_left (hu 1).2 (hk 0).le,
      mul_le_mul_of_nonneg_left (hu 5).1 (mul_pos (hk 0) hα).le,
      mul_le_mul_of_nonneg_left (he₂.trans (filter_le hk hm (h 5).pos)) (mul_pos (hk 0) hα).le]
  have hd := add_pos (hk 3) (hk 4)
  have hq : 0 < productive k := div_pos (mul_pos (hk 2) (hk 4)) hd
  have h₂ : m * M 2 ≤ (k 3 + k 4) * (M 1 - M 2) := by
    obtain ⟨_,_,u,e,hu,_,_,hi,heq⟩ := ho 2
    norm_num [motion,hi] at heq
    linarith only [heq,mul_le_mul_of_nonneg_left (hu 1).2 hd.le]
  have ht : M 2 ≤ M 1 := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [h₂,mul_nonneg hm.le (h 2).pos]
  have hv : m * M 1 + (k 2 * k 3 / (k 3 + k 4) + productive k) * (M 1 - M 2) +
      productive k * M 2 ≤ productive k * (M 3 + 2 * M 5) := by
    obtain ⟨_,_,u,_,hu,_,_,hi,heq⟩ := ho 1
    norm_num [motion,hi] at heq
    have hD := div_pos (mul_pos (hk 2) (hk 3)) hd
    linarith only [heq,mul_le_mul_of_nonneg_left ((hu 0).2.trans h₀) (hk 1).le,
      congrArg (fun z => z * M 5) (Driven.supply hk),
      mul_le_mul_of_nonneg_left (hu 2).2 hD.le,mul_le_mul_of_nonneg_left (hu 3).2 hq.le]
  have hid : k 2 * k 3 / (k 3 + k 4) + productive k = k 2 := by
    unfold productive
    rw [← add_div,div_eq_iff hd.ne']
    ring
  have he : productive k * (1 / k 4) = k 2 / (k 3 + k 4) := by
    unfold productive
    have hf := hk 4
    field_simp
  rw [hid] at hv
  have hs : k 2 / (k 3 + k 4) * (m * M 2) ≤ k 2 * (M 1 - M 2) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_left h₂ (hk 2).le]
  apply le_of_mul_le_mul_left _ hq
  linarith only [hv,hs,mul_le_mul_of_nonneg_left ht hm.le,
    congrArg (fun z => z * m * M 2) he,
    congrArg (fun z => z * m * M 2) (mul_div_cancel₀ (1:ℝ) hq.ne')]

/-- A lower bound on transfer residence, allowing the current free
unphosphorylated regulator concentration to vary all the way down to zero. -/
def transferTime (k : Fin 11 → ℝ) (R : ℝ) :=
  1 / k 7 + (1 + k 6 / k 7) / (k 5 * R)

theorem downstream (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    (h : ∀ i, Peak T (row k 0 y i) (M i)) (hr : 0 < R) (hp : M 5 < M 3) :
    M 3 + m * transferTime k R * M 3 ≤ M 2 := by
  have ho := oriented_row hk hm hy hT h (filter_bound hk hm hT h)
  have h₃ : m * M 3 ≤ k 7 * (M 4 - M 3) := by
    obtain ⟨_,_,u,_,hu,_,_,hi,he⟩ := ho 3
    norm_num [motion,hi] at he
    linarith only [he,mul_le_mul_of_nonneg_left (hu 4).2 (hk 7).le]
  have h' : M 3 ≤ M 4 := by
    apply le_of_mul_le_mul_left _ (hk 7)
    linarith only [h₃,mul_nonneg hm.le (h 3).pos]
  obtain ⟨x,hx,u,e,hu,_,he₂,hi,he⟩ := ho 4
  norm_num [motion,hi] at he
  have h₀ : 0 ≤ x 4 := hT.base.nonneg x hx 4
  have h₁ : x 4 ≤ R := by
    have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun (hT.base.totals x hx) 1
    linarith only [ht,hT.base.nonneg x hx 5,hT.base.nonneg x hx 6,hT.base.nonneg x hx 7]
  have hb : m * M 3 + k 6 * (M 4 - M 3) ≤ k 5 * x 4 * (u 2 - M 4) := by
    have hv := (he₂.trans (filter_le hk hm (h 5).pos)).trans (hp.le.trans h')
    linarith only [he,mul_le_mul_of_nonneg_left h' hm.le,
      mul_le_mul_of_nonneg_left (hu 3).2 (hk 6).le,
      mul_le_mul_of_nonneg_left hv (mul_pos (hk 5) (hy.1 3)).le]
  have hu₂ : M 4 ≤ u 2 := by
    by_contra! hn
    linarith only [hb,mul_pos hm ((h 5).pos.trans_lt hp),
      mul_nonneg (hk 6).le (sub_nonneg.mpr h'),
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hk 5).le h₀) (sub_nonpos.mpr hn.le)]
  have hg := mul_pos (hk 5) hr
  have hh := hk 7
  have hf := hk 5
  unfold transferTime
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (hb.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (hk 5).le)
      (sub_le_sub (hu 2).2 (le_refl (M 4))) (sub_nonneg.mpr hu₂) hg.le)) hh.le,
    mul_le_mul_of_nonneg_left h₃ (add_pos (hk 6) hg).le]


/-- Total time used by the comparison, at maximal free regulator. -/
def transit (k : Fin 11 → ℝ) (R : ℝ) :=
  1 / productive k + 1 / k 4 + transferTime k R

theorem transit_peak (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    (h : ∀ i, Peak T (row k 0 y i) (M i)) (hr : 0 < R) {c : ℝ}
    (hc : 1 ≤ c) (ht : 2 ≤ m * transit k R * c) :
    M 3 ≤ c * M 5 ∧ M 2 ≤ (c + 2) * M 5 := by
  have hq : 0 < productive k := div_pos (mul_pos (hk 2) (hk 4)) (add_pos (hk 3) (hk 4))
  have hu := upstream hk hm hy hT h
  have hd := add_pos (one_div_pos.mpr hq) (one_div_pos.mpr (hk 4))
  have he : 0 < transferTime k R := add_pos (one_div_pos.mpr (hk 7))
    (div_pos (add_pos zero_lt_one (div_pos (hk 6) (hk 7))) (mul_pos (hk 5) hr))
  have hv : M 3 ≤ c * M 5 := by
    rcases le_or_gt (M 3) (M 5) with hp|hp
    · exact hp.trans (le_mul_of_one_le_left (h 5).pos hc)
    have hl := downstream hk hm hy hT h hr hp
    have hs : M 3 ≤ M 2 := by
      linarith only [hl,mul_nonneg (mul_pos hm he).le (h 3).pos]
    apply le_of_mul_le_mul_left _ (mul_pos hm (add_pos hd he))
    unfold transit at ht
    linarith only [hu,hl,mul_le_mul_of_nonneg_left hs (mul_pos hm hd).le,
      mul_le_mul_of_nonneg_right ht (h 5).pos]
  exact ⟨hv,by linarith only [hv,hu,mul_nonneg (mul_pos hm hd).le (h 2).pos]⟩

theorem transit_stock (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    (h : ∀ i, Peak T (row k 0 y i) (M i)) (hr : 0 < R) {c : ℝ}
    (hc : 1 ≤ c) (ht : 2 ≤ m * transit k R * c)
    {U : Filters.Index → ℝ} (hu : ∀ i, Peak (Prod.fst '' T) (obs y i) (U i)) :
    U 0 ≤ (6 + 4 * c) * M 5 := by
  obtain ⟨hv,ht'⟩ := transit_peak hk hm hy hT h hr hc ht
  have h₅ := (h 5).pos
  have h₃ : U 3 ≤ (2 * c + 2) * M 5 := by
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

/-- A sufficient test using only the removal association constant,
the regulator total, growth and a lower bound on path duration. -/
theorem transit_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hR : 0 < R)
    {c : ℝ} (hc : 1 ≤ c) (ht : 2 ≤ m * transit k R * c)
    (hs : (8 + 4 * c) * k 8 * R ≤ m ∨ (c = 1 ∧ 10 * k 8 * R ≤ m)) :
    ∀ E, 0 < E → Global k m E R := by
  intro E hE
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
    have h₀ := transit_stock hk hm hy hT h hR hc ht hu
    have hx₀ := mul_le_mul_of_nonneg_left h₀ (mul_pos (hk 8) hR).le
    rcases hs with hs|⟨rfl,hs⟩
    · have hkR : 2 * k 8 * R ≤ m := by
        linarith only [hs,mul_le_mul_of_nonneg_right hc (mul_pos (hk 8) hR).le,
          mul_pos (hk 8) hR]
      have hv := weighted_pool hk hm hy hT h hkR hR
      linarith only [he,hx₀,mul_le_mul_of_nonneg_left hv (hk 8).le,
        mul_le_mul_of_nonneg_right hs hpos.le]
    have hv := (transit_peak hk hm hy hT h hR hc ht).1
    linarith only [he,hx₀,mul_le_mul_of_nonneg_left hv (mul_pos (hk 8) (hy.1 0)).le,
      mul_le_mul_of_nonneg_right hs hpos.le]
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

theorem slow_transfer_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hR : 0 < R)
    (hs : 10 * k 8 * R ≤ m) (ht : 2 * k 7 ≤ m ∨ 2 * k 4 ≤ m ∨ 2 * k 5 * R ≤ m) :
    ∀ E, 0 < E → Global k m E R := by
  apply transit_global hk hm hR (c := 1) le_rfl _ (Or.inr ⟨rfl,hs⟩)
  have hq : 0 < productive k := div_pos (mul_pos (hk 2) (hk 4)) (add_pos (hk 3) (hk 4))
  have h₁ := mul_pos hm (one_div_pos.mpr hq)
  have h₂ := mul_pos hm (one_div_pos.mpr (hk 4))
  have h₃ := mul_pos hm (one_div_pos.mpr (hk 7))
  have h₄ := mul_pos hm (div_pos (add_pos zero_lt_one (div_pos (hk 6) (hk 7)))
    (mul_pos (hk 5) hR))
  unfold transit transferTime
  simp only [mul_one,mul_add]
  rcases ht with h|h|h
  · have hx : 2 ≤ m * (1 / k 7) := by
      rw [← mul_div_assoc,le_div_iff₀ (hk 7)]
      simpa using h
    linarith only [hx,h₁,h₂,h₄]
  · have hx : 2 ≤ m * (1 / k 4) := by
      rw [← mul_div_assoc,le_div_iff₀ (hk 4)]
      simpa using h
    linarith only [hx,h₁,h₃,h₄]
  have hx : 2 ≤ m * ((1 + k 6 / k 7) / (k 5 * R)) := by
    rw [← mul_div_assoc,le_div_iff₀ (mul_pos (hk 5) hR)]
    linarith only [h,mul_pos hm (div_pos (hk 6) (hk 7))]
  linarith only [hx,h₁,h₂,h₃]

end LeanTheory.CRN.Design.Critical.Lifted
