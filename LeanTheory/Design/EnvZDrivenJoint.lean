/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenPotential

/-! # Joint control of output and removal deviations -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}

/-- A weighted average of the donor and complex errors controls the ADP stock. -/
theorem joint_stock (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i)) (ha : k 0 ≤ k 3 + k 4)
    (hr : R ≤ 1.5 * y 4)
    (hq' : 60 * (y 3 + y 5) ≤ y 1 + y 2)
    (hd : 100 * (y 3 + y 5) ≤ y 4) (hh : 3 * (y 3 + y 5) ≤ y 7)
    (hmin : ∀ x ∈ S, 0.5 * y 4 ≤ x 4)
    {B : ℝ} (hB : M 6 ≤ B) (hV : y 7 * M 4 ≤ (y 6 + y 7) * B) :
    M 0 ≤ B ∧ M 3 ≤ B := by
  have hu (hx : M 6 < M 0) : M 0 < M 3 := by
    apply lt_of_mul_lt_mul_left _ (mul_pos (hk 1) (hy.1 1)).le
    have hs := add_pos (hy.1 1) (hy.1 2)
    linarith only [nucleotide_full hk hm hy hS h ha,
      mul_lt_mul_of_pos_left hx (mul_pos hs (hk 0)),
      mul_nonneg (mul_pos hs hm).le (h 0).pos]
  let V := min (M 4 + M 5) (0.5 * y 4)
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
  let P := 2 * D + 2 * q * (M 0 + M 3)
  have hp : 0 ≤ P := by
    have := (h 0).pos
    have := (h 3).pos
    unfold P
    positivity
  have hP (x) (hx : x ∈ S) : x 3 ≤ P := donor_deviation hk hm hy hS h hmin hx
  obtain ⟨hc,hi⟩ := bounded_split hk hm hy hS h hp hP hv₀ hv
  have hq₀ : q ≤ 1 / 60 := by
    apply (div_le_iff₀ (add_pos (hy.1 1) (hy.1 2))).mpr
    unfold D
    linarith only [hq']
  have hb : P * V / y 4 ≤ B / 3 + 0.02 * M 5 + (M 0 + M 3) / 60 := by
    rw [div_le_iff₀ (hy.1 4)]
    have v₁ : V ≤ M 4 + M 5 := min_le_left _ _
    have v₂ : V ≤ 0.5 * y 4 := min_le_right _ _
    have hu' : 3 * D ≤ y 7 := hh
    have hd' : 100 * D ≤ y 4 := hd
    have hr' : y 6 + y 7 ≤ 0.5 * y 4 := by linarith only [hr,ht,hy.1 5]
    unfold P
    linarith only [mul_le_mul_of_nonneg_left v₁ hD.le,
      mul_le_mul_of_nonneg_left v₂ (mul_nonneg hq.le (add_nonneg (h 0).pos (h 3).pos)),
      mul_le_mul_of_nonneg_right hq₀ (mul_nonneg (add_nonneg (h 0).pos (h 3).pos) (hy.1 4).le),
      mul_le_mul_of_nonneg_right hd' (h 5).pos, mul_le_mul_of_nonneg_right hu' (h 4).pos,
      hV,mul_le_mul_of_nonneg_right hr' ((h 6).pos.trans hB)]
  change 3 * M 3 ≤ 5 * (q * (M 0 + M 3) + P * V / y 4) at hi
  have hy' : M 3 ≤ B := by
    by_contra! ht'
    have hx : M 0 ≤ M 3 := by
      rcases le_or_gt (M 0) (M 6) with h₀|h₀
      · exact h₀.trans (hB.trans ht'.le)
      exact (hu h₀).le
    linarith only [hi,hb,hc,ht',hx,(h 3).pos,
      mul_le_mul_of_nonneg_right hq₀ (add_nonneg (h 0).pos (h 3).pos)]
  exact ⟨le_of_not_gt fun hn => (not_lt_of_ge hy') (hn.trans (hu (hB.trans_lt hn))),hy'⟩

/-- Convergence from a regulator floor without any comparison of flux to growth. -/
theorem joint_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hy : Growth.PositiveSteady k m E R y) (ha : k 0 ≤ k 3 + k 4)
    (hr : R ≤ 1.5 * y 4)
    (hq' : 60 * (y 3 + y 5) ≤ y 1 + y 2)
    (hd : 100 * (y 3 + y 5) ≤ y 4) (hh : 3 * (y 3 + y 5) ≤ y 7)
    (hmin : ∀ {S : Set State}, Core k m E R S → ∀ x ∈ S, 0.5 * y 4 ≤ x 4)
    {β : ℝ} (hb : 0 < β) (hb' : β ≤ 1) (he : β * (k 9 + k 10) = k 10)
    (hs : (2 * cycleRate k m + 2 * β * k 8 * R + 2 * m + 4 * (β * k 8 * y 0)) * y 7 <
      (m + β * k 8 * y 0) * (y 6 + y 7)) :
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
    let B := max (U 6) (y 7 * U 4 / P)
    have hP : 0 < P := add_pos (hy.1 6) (hy.1 7)
    have hB : U 6 ≤ B := le_max_left _ _
    have h₄ : y 7 * U 4 ≤ P * B := by
      rw [mul_comm P,← div_le_iff₀ hP]
      exact le_max_right _ _
    obtain ⟨hX,hD⟩ := joint_stock hk hm hy hS hu ha hr hq' hd hh (hmin hS) hB h₄
    have hV := brake_radius hk hm hy hS hu hX hD hB hb hb' he
    have hl : y 7 * U 4 < P * B := by
      apply lt_of_mul_lt_mul_left _ (add_pos hm (mul_pos (mul_pos hb (hk 8)) (hy.1 0))).le
      unfold P
      linarith only [mul_le_mul_of_nonneg_right hV (hy.1 7).le,
        mul_lt_mul_of_pos_right hs (hp.trans_le hB)]
    have hEq : B = U 6 := by
      have hlt : y 7 * U 4 / P < B := (div_lt_iff₀ hP).mpr (by rw [mul_comm B]; exact hl)
      exact le_antisymm (le_of_not_gt fun hgt => (lt_irrefl B) (max_lt hgt hlt)) hB
    rw [hEq] at hX hl
    obtain ⟨x,hx,u,hb₀,hi,heq⟩ := oriented hm hy hS hu 6
    norm_num [rhs,hi] at heq
    have hlow : (y 6 + y 7) * U 6 ≤ y 7 * U 4 := by
      apply le_of_mul_le_mul_left _ hK
      linarith only [congrArg (fun t => t * y 6) heq,
        congrArg (fun t => (U 4 - U 6) * t) h₇,
        mul_le_mul_of_nonneg_left ((hb₀ 0).2.trans hX)
          (mul_nonneg (mul_nonneg (hk 8).le (hS.nonneg x hx 6)) (hy.1 6).le),
        mul_le_mul_of_nonneg_left (hb₀ 4).2 (mul_pos (mul_pos (hk 8) (hy.1 0)) (hy.1 6)).le]
    exact hl.not_ge hlow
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
