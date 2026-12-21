/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenCascade

/-! # Relative errors at arbitrary nucleotide ordering -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}

/-- The donor comparison only needs a bound on the excess ADP displacement. -/
theorem relative_excess (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hr : R ≤ 1.43 * y 4)
    (hq' : 20 * (y 3 + y 5) ≤ y 1 + y 2)
    (hd : 1000 * (y 3 + y 5) ≤ y 4)
    (hmin : ∀ x ∈ S, 0.42 * y 4 ≤ x 4)
    {B : ℝ} (hn : 0 ≤ B)
    (hw : M 0 - 2 * M 3 ≤ 0.04 * (y 1 + y 2) * B)
    (hV : 2.1 * M 4 ≤ (y 6 + y 7) * B) :
    M 3 ≤ (y 3 + y 5) * B ∧
      M 0 + M 3 ≤ 0.19 * (y 1 + y 2) * B := by
  let V := min (M 4 + M 5) (0.58 * y 4)
  let D := y 3 + y 5
  let q := D / (y 1 + y 2)
  have hD : 0 < D := add_pos (hy.1 3) (hy.1 5)
  have hq : 0 < q := div_pos hD (add_pos (hy.1 1) (hy.1 2))
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hv (x) (hx : x ∈ S) : |x 4 - y 4| ≤ V := by
    have ht' : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
    have he : x 4 - y 4 = -(obs y 4 x + obs y 5 x) := by
      norm_num [obs,Filters.read]
      linarith only [ht,ht']
    refine le_min ?_ (abs_le.mpr ?_)
    · rw [he,abs_neg]
      exact (abs_add_le _ _).trans (add_le_add ((h 4).bound x hx) ((h 5).bound x hx))
    constructor <;> linarith only [ht',hr,hmin x hx,hS.nonneg x hx 5,hS.nonneg x hx 6,
      hS.nonneg x hx 7]
  have hv₀ : 0 ≤ V := le_min (add_nonneg (h 4).pos (h 5).pos)
    (mul_nonneg (by norm_num) (hy.1 4).le)
  let P := D + M 3
  have hp : 0 ≤ P := add_nonneg hD.le (h 3).pos
  have hP (x) (hx : x ∈ S) : x 3 ≤ P := by
    have hi := (le_abs_self _).trans ((h 3).bound x hx)
    norm_num [obs,Filters.read] at hi
    unfold P D
    linarith only [hi,hS.nonneg x hx 5]
  obtain ⟨hc,hi⟩ := cascade_split hk hm hy hS h hp hP hv₀ hv
  have hb : P * V / y 4 ≤ 0.205 * D * B + 0.001 * M 5 + 0.58 * M 3 := by
    rw [div_le_iff₀ (hy.1 4)]
    have v₁ : V ≤ M 4 + M 5 := min_le_left _ _
    have v₂ : V ≤ 0.58 * y 4 := min_le_right _ _
    have hd' : 1000 * D ≤ y 4 := hd
    have hr' : y 6 + y 7 ≤ 0.43 * y 4 := by linarith only [hr,ht,hy.1 5]
    unfold P
    linarith only [mul_le_mul_of_nonneg_left v₁ hD.le,
      mul_le_mul_of_nonneg_left v₂ (h 3).pos,mul_pos hD (hy.1 4),
      mul_le_mul_of_nonneg_right hd' (h 5).pos,mul_le_mul_of_nonneg_left hV hD.le,
      mul_le_mul_of_nonneg_right hr' (mul_nonneg hD.le hn),mul_nonneg (mul_pos hD (hy.1 4)).le hn]
  change M 3 ≤ q * (M 0 + M 3) + P * V / y 4 at hi
  have hy' : M 3 ≤ D * B := by
    by_contra! ht'
    have hqS : q * (y 1 + y 2) = D :=
      div_mul_cancel₀ _ (add_pos (hy.1 1) (hy.1 2)).ne'
    have hq₁ : q ≤ 1 / 20 := by
      apply (div_le_iff₀ (add_pos (hy.1 1) (hy.1 2))).mpr
      unfold D
      linarith only [hq']
    have hq₂ : q * (M 0 + M 3) ≤ 0.19 * M 3 := by
      linarith only [congrArg (fun t => t * B) hqS,mul_le_mul_of_nonneg_left hw hq.le,
        mul_le_mul_of_nonneg_right hq₁ (h 3).pos,ht']
    linarith only [hi,hb,hc,ht',hq₂,(h 3).pos]
  change 20 * D ≤ _ at hq'
  exact ⟨hy',by linarith only [hw,hy',mul_le_mul_of_nonneg_right hq' hn]⟩

/-- Control donor displacement relative to steady donor at either nucleotide ordering. -/
theorem relative_stock (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hr : R ≤ 1.43 * y 4)
    (hq' : 20 * (y 3 + y 5) ≤ y 1 + y 2)
    (hha : y 7 ≤ 0.04 * y 0)
    (hd : 1000 * (y 3 + y 5) ≤ y 4)
    (hmin : ∀ x ∈ S, 0.42 * y 4 ≤ x 4)
    {B : ℝ} (hB : M 6 ≤ y 7 * B) (hV : 2.1 * M 4 ≤ (y 6 + y 7) * B) :
    M 0 ≤ (y 7 + 2 * (y 3 + y 5)) * B ∧ M 3 ≤ (y 3 + y 5) * B ∧
      M 0 + M 3 ≤ 0.19 * (y 1 + y 2) * B := by
  have hn : 0 ≤ B := nonneg_of_mul_nonneg_right ((h 6).pos.trans hB) (hy.1 7)
  have hu := Lifted.nucleotide_stock hk hm hy hS h
  have hw : M 0 - 2 * M 3 ≤ 0.04 * (y 1 + y 2) * B := by
    apply le_of_mul_le_mul_left _ (add_pos (hy.1 0) (add_pos (hy.1 1) (hy.1 2)))
    have ht' : M 6 ≤ 0.04 * y 0 * B := hB.trans (mul_le_mul_of_nonneg_right hha hn)
    have hs := add_pos (hy.1 1) (hy.1 2)
    linarith only [attenuate hk hm hy hS h,mul_le_mul_of_nonneg_left ht' hs.le,
      mul_nonneg (mul_pos hs hs).le hn]
  obtain ⟨hy',hs⟩ := relative_excess hk hm hy hS h hr hq' hd hmin hn hw hV
  exact ⟨by linarith only [hy',hu,hB],hy',hs⟩


/-- Relative errors close at either nucleotide ordering. -/
theorem relative_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : R ≤ 1.43 * y 4)
    (hq' : 20 * (y 3 + y 5) ≤ y 1 + y 2)
    (hha : y 7 ≤ 0.04 * y 0)
    (hd : 1000 * (y 3 + y 5) ≤ y 4)
    (hmin : ∀ {S : Set State}, Core k m E R S → ∀ x ∈ S, 0.42 * y 4 ≤ x 4)
    {β : ℝ} (hb : 0 < β) (hb' : β ≤ 1) (he : β * (k 9 + k 10) = k 10)
    (hkR : 4 * k 8 * R * (y 7 + 2 * (y 3 + y 5)) ≤ (k 9 + k 10 + m) * y 7)
    (hs : 2.1 * (0.19 * (k 4 * y 2) + (2 * β * k 8 * R + 2 * m + 4 * (β * k 8 * y 0)) *
      (y 7 + 2 * (y 3 + y 5))) < (m + β * k 8 * y 0) * (y 6 + y 7)) :
    Global k m E R := by
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  have hK := add_pos (add_pos (hk 9) (hk 10)) hm
  apply global_of_attractor hk hm hE hR y hy
  intro S hS _ w hw
  obtain ⟨M,h⟩ := peaks_exist hS ⟨w,hw⟩ y
  obtain ⟨U,hu⟩ := peaks hS ⟨w,hw⟩ y
  have hh : U 6 = 0 := by
    by_contra hn
    have hp := lt_of_le_of_ne (hu 6).pos (Ne.symm hn)
    let P := y 6 + y 7
    let L := y 7 + 2 * (y 3 + y 5)
    let B := max (U 6 / y 7) (2.1 * U 4 / P)
    have hP : 0 < P := add_pos (hy.1 6) (hy.1 7)
    have hB : U 6 ≤ y 7 * B := by
      rw [mul_comm,← div_le_iff₀ (hy.1 7)]
      exact le_max_left _ _
    have hB' : 0 < B := (div_pos hp (hy.1 7)).trans_le (le_max_left _ _)
    have h₄ : 2.1 * U 4 ≤ P * B := by
      rw [mul_comm P,← div_le_iff₀ hP]
      exact le_max_right _ _
    obtain ⟨hX,hD,hW⟩ := relative_stock hk hm hy hS hu hr hq' hha hd (hmin hS) hB h₄
    have h₀ : (y 3 + y 5) * B ≤ L * B := by
      apply mul_le_mul_of_nonneg_right _ hB'.le
      unfold L
      linarith only [hy.1 7,hy.1 3,hy.1 5]
    have h₁ : U 6 ≤ L * B := hB.trans (mul_le_mul_of_nonneg_right
      (by unfold L; linarith only [hy.1 3,hy.1 5]) hB'.le)
    have ht₀ : k 4 * U 2 ≤ 0.19 * (k 4 * y 2) * B := by
      have ha := mul_le_mul_of_nonneg_left (nucleotide_atp hk hm hy hS hu) (hk 4).le
      rw [← mul_assoc,← mul_div_assoc,← cycle_balance hk hm hy,
        mul_div_cancel_right₀ _ (add_pos (hy.1 1) (hy.1 2)).ne'] at ha
      linarith only [ha,mul_le_mul_of_nonneg_left hW (cycle_positive hk hm).le,
        congrArg (fun t => t * B) (cycle_balance hk hm hy)]
    have hV := brake_input hk hm hy hS hu hX (hD.trans h₀) h₁ ht₀ hb hb' he
    have hl : 2.1 * U 4 < P * B := by
      apply lt_of_mul_lt_mul_left _ (add_pos hm (mul_pos (mul_pos hb (hk 8)) (hy.1 0))).le
      unfold P
      linarith only [hV,mul_lt_mul_of_pos_right hs hB']
    have hEq : U 6 = y 7 * B := by
      have hlt : 2.1 * U 4 / P < B := (div_lt_iff₀ hP).mpr (by rw [mul_comm B]; exact hl)
      have eq : B = U 6 / y 7 :=
        le_antisymm (le_of_not_gt fun hgt => (lt_irrefl B) (max_lt hgt hlt)) (le_max_left _ _)
      rw [eq,mul_div_cancel₀ _ (hy.1 7).ne']
    obtain ⟨x,hx,u,hb₀,hi,heq⟩ := oriented hm hy hS hu 6
    norm_num [rhs,hi] at heq
    have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
    have hxr : x 6 ≤ R := by linarith only [ht,hS.nonneg x hx 4,hS.nonneg x hx 5,hS.nonneg x hx 7]
    have hL : 0 < L := by unfold L; have := hy.1 7; have := hy.1 3; have := hy.1 5; positivity
    have hb₁ : k 8 * x 6 * (u 0 - U 6) ≤ k 8 * R * (L * B) := by
      apply mul_le_mul_of_nonneg_left (show u 0 - U 6 ≤ L * B by
        linarith only [hp,((hb₀ 0).2.trans hX : u 0 ≤ L * B)]) (mul_nonneg (hk 8).le
          (hS.nonneg x hx 6)) |>.trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxr (hk 8).le)
        (mul_pos hL hB').le
    rw [hEq] at heq hb₁
    change 4 * k 8 * R * L ≤ _ at hkR
    have hl : 2 * U 4 < P * B := by linarith only [hl,(hu 4).pos]
    unfold P at hl
    linarith only [heq,hb₁,congrArg (fun t => t * B) h₇,
      mul_le_mul_of_nonneg_right hkR hB'.le,mul_pos (mul_pos hK (hy.1 7)) hB',
      mul_lt_mul_of_pos_left ((mul_le_mul_of_nonneg_left (hb₀ 4).2
        (by norm_num : (0:ℝ) ≤ 2)).trans_lt hl) (mul_pos (hk 8) (hy.1 0)),
      mul_pos (mul_pos (mul_pos (hk 8) (hy.1 0)) (hy.1 7)) hB']
  have hz : M 5 = 0 := by
    obtain ⟨x,hx,he⟩ := (h 5).attained
    exact le_antisymm (he.ge.trans (((hu 6).bound x hx).trans_eq hh)) (h 5).pos
  obtain ⟨ha,hz',ht,hv,hd⟩ := comparison hk hm hy hS h (recycle_bounds hk hm hy)
  rw [hz,mul_zero] at ha hz' ht hv hd
  apply recover hk hm hy hS hw
  intro i
  apply abs_nonpos_iff.mp
  apply ((h i).bound w hw).trans
  fin_cases i <;> norm_num <;> first | assumption | exact hz.le

end LeanTheory.CRN.Design.Critical.Driven
