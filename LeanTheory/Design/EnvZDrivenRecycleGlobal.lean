/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenRecycle

/-! # Convergence using actual flux and sensor occupancy -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}

/-- A weighted average of the donor and complex errors controls the ADP stock. -/
theorem recycle_stock (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i)) (ha : k 0 ≤ k 3 + k 4)
    (hg : 2 * ((y 3 + y 5) / (y 1 + y 2)) + E * ((recycle k y + k 10) / m) / y 4 ≤ 0.6) :
    M 0 ≤ M 6 := by
  by_contra! hx
  have hu : M 0 < M 3 := by
    apply lt_of_mul_lt_mul_left _ (mul_pos (hk 1) (hy.1 1)).le
    have hs := add_pos (hy.1 1) (hy.1 2)
    linarith only [nucleotide_full hk hm hy hS h ha,
      mul_lt_mul_of_pos_left hx (mul_pos hs (hk 0)),
      mul_nonneg (mul_pos hs hm).le (h 0).pos]
  have hw := div_pos (add_pos (recycle_pos hk hy) (hk 10)) hm
  have ht := (recycle_split hk hm hy hS h (mul_nonneg hw.le (h 6).pos)
    (recycle_input hk hm hy hS h)).2
  rw [← mul_assoc, mul_div_right_comm] at ht
  linarith only [ht,mul_le_mul_of_nonneg_right hg (h 3).pos,
    mul_lt_mul_of_pos_left hu (div_pos (add_pos (hy.1 3) (hy.1 5)) (add_pos (hy.1 1) (hy.1 2))),
    mul_lt_mul_of_pos_left (hx.trans hu) (div_pos (mul_pos hE hw) (hy.1 4))]

/-- Convergence from steady production and occupancies. -/
theorem recycle_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hy : Growth.PositiveSteady k m E R y) (ha : k 0 ≤ k 3 + k 4)
    (hg : 2 * ((y 3 + y 5) / (y 1 + y 2)) + E * ((recycle k y + k 10) / m) / y 4 ≤ 0.6)
    (hf : (recycle k y + k 10) / m * y 7 < y 6 + y 7) :
    Global k m E R := by
  let c := (recycle k y + k 10) / m
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  have hK := add_pos (add_pos (hk 9) (hk 10)) hm
  have hsmall : k 8 * y 0 * c < k 9 + k 10 + m + k 8 * y 0 := by
    apply lt_of_mul_lt_mul_right _ (hy.1 6).le
    linarith only [mul_lt_mul_of_pos_left hf hK,congrArg (fun t => (c - 1) * t) h₇]
  apply global_of_attractor hk hm hE hR y hy
  intro S hS _ w hw
  obtain ⟨M,h⟩ := peaks_exist hS ⟨w,hw⟩ y
  obtain ⟨U,hu⟩ := peaks hS ⟨w,hw⟩ y
  have hV : U 4 ≤ c * U 6 := by
    obtain ⟨x,hx,he⟩ := (hu 4).attained
    obtain ⟨v,hv,he'⟩ := (h 5).attained
    have h₅ : M 5 ≤ U 6 := he'.ge.trans ((hu 6).bound v hv)
    have hq : 0 < recycle k y := recycle_pos hk hy
    exact he.ge.trans (((h 3).bound x hx).trans
      ((comparison hk hm hy hS h (recycle_bounds hk hm hy)).2.2.2.1.trans
        (mul_le_mul_of_nonneg_left h₅ (div_pos (add_pos hq (hk 10)) hm).le)))
  have hX := recycle_stock hk hm hE hy hS hu ha hg
  have hh : U 6 = 0 := by
    by_contra hn
    have hp := lt_of_le_of_ne (hu 6).pos (Ne.symm hn)
    obtain ⟨x,hx,u,hb,hi,he⟩ := oriented hm hy hS hu 6
    norm_num [rhs,hi] at he
    linarith only [he,mul_le_mul_of_nonneg_left ((hb 0).2.trans hX)
      (mul_nonneg (hk 8).le (hS.nonneg x hx 6)),
      mul_le_mul_of_nonneg_left ((hb 4).2.trans hV) (mul_pos (hk 8) (hy.1 0)).le,
      mul_lt_mul_of_pos_right hsmall hp]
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

/-- A pool test at high regulator abundance. No lower bound on the
fraction phosphorylated and no upper bound on ATP-cycle capacity. -/
theorem recycle_pools (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (ha : k 0 ≤ k 3 + k 4)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (hu : 40 * (y 3 + y 5) ≤ y 1 + y 2) (hh : 10 * y 7 ≤ y 0 + y 1 + y 2)
    (ho : k 10 * E ≤ 0.1 * m * (y 6 + y 7)) :
    Global k m E R := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  norm_num [envz_field] at h₃ h₅
  let L := y 0 + y 1 + y 2
  let w := (recycle k y + k 10) / m
  have hw : 0 < w := div_pos (add_pos (recycle_pos hk hy) (hk 10)) hm
  have hL : 0 < L := add_pos (add_pos (hy.1 0) (hy.1 1)) (hy.1 2)
  have h₀ : w * L ≤ 1.1 * (y 6 + y 7) + (y 3 + y 5) := by
    apply le_of_mul_le_mul_left _ hm
    rw [← mul_assoc,show m * w = recycle k y + k 10 from mul_div_cancel₀ _ hm.ne',
      add_mul,show recycle k y * L = k 4 * y 2 from div_mul_cancel₀ _ hL.ne']
    unfold L
    linarith only [ho,h₃,h₅,GrowingPair.flux hy,congrArg (fun t => k 10 * t) he,
      mul_pos (hk 10) (add_pos (hy.1 3) (hy.1 5))]
  apply recycle_global hk hm hE (by linarith only [hr,hE]) hy ha
  · have h₁ : E ≤ 1.125 * L := by unfold L; linarith only [he,hh,hu,hy.1 0]
    have h₂ : E * w / y 4 ≤ 0.55 := by
      rw [div_le_iff₀ (hy.1 4)]
      have hb := mul_le_mul_of_nonneg_right h₁ hw.le
      linarith only [hE,hy.1 5,hb,h₀,hr,hp,hu,he,ht,hy.1 0,hy.1 3,hy.1 7]
    have h₄ : (y 3 + y 5) / (y 1 + y 2) ≤ 0.025 := by
      rw [div_le_iff₀ (add_pos (hy.1 1) (hy.1 2))]
      linarith only [hu]
    linarith only [h₂,h₄]
  have hs : y 3 + y 5 ≤ 0.025 * L := by unfold L; linarith only [hu,hy.1 0]
  have hb : w * y 7 ≤ 0.11 * (y 6 + y 7) + 0.025 * y 7 := by
    by_cases hc : w ≤ 0.025
    · linarith only [mul_le_mul_of_nonneg_right hc (hy.1 7).le,hy.1 6,hy.1 7]
    have hl : 10 * y 7 ≤ L := hh
    linarith only [h₀,hs,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (le_of_not_ge hc))]
  linarith only [hb,hy.1 6,hy.1 7]

end LeanTheory.CRN.Design.Critical.Driven
