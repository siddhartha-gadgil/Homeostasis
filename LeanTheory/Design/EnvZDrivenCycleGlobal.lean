/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenCycle

/-! # Supply with arbitrarily high ATP occupancy -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}

/-- Close the cycle comparison with a given peak bound for ADP-loaded sensor. -/
theorem peak_close (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hy : Growth.PositiveSteady k m E R y) {σ : ℝ} (hσ : 1 ≤ σ)
    {Y : ℝ} (hY : ∀ {S : Set State}, Core k m E R S → ∀ x ∈ S, x 6 ≤ Y)
    (hbound : ∀ {S : Set State} {U : Filters.Index → ℝ}, Core k m E R S →
      (∀ i, Peak S (obs y i) (U i)) →
      U 4 ≤ (cycleRate k m + k 10) / m * U 6 →
      (y 1 + y 2) * (U 0 - U 6) ≤ 1.5 * y 0 * σ * U 6)
    (hf : (1.5 * σ * Y + (y 1 + y 2) * ((cycleRate k m + k 10) / m)) * y 7 <
      (y 6 + y 7) * (y 1 + y 2)) :
    Global k m E R := by
  let c := (cycleRate k m + k 10) / m
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  have hK := add_pos (add_pos (hk 9) (hk 10)) hm
  have hsmall : (1.5 * σ * Y + (y 1 + y 2) * c) * k 8 * y 0 <
      (k 9 + k 10 + m + k 8 * y 0) * (y 1 + y 2) := by
    apply lt_of_mul_lt_mul_right _ (hy.1 6).le
    linarith only [mul_lt_mul_of_pos_left hf hK,
      congrArg (fun t => (1.5 * σ * Y + (y 1 + y 2) * c - (y 1 + y 2)) * t) h₇]
  apply global_of_attractor hk hm hE hR y hy
  intro S hS _ w hw
  obtain ⟨M,h⟩ := peaks_exist hS ⟨w,hw⟩ y
  obtain ⟨U,hu⟩ := peaks hS ⟨w,hw⟩ y
  have hV : U 4 ≤ c * U 6 := by
    obtain ⟨x,hx,he⟩ := (hu 4).attained
    obtain ⟨v,hv,he'⟩ := (h 5).attained
    have h₅ : M 5 ≤ U 6 := he'.ge.trans ((hu 6).bound v hv)
    have hq : 0 < cycleRate k m := cycle_positive hk hm
    exact he.ge.trans (((h 3).bound x hx).trans
      ((comparison hk hm hy hS h (cycle_bounds hk hm)).2.2.2.1.trans
        (mul_le_mul_of_nonneg_left h₅ (div_pos (add_pos hq (hk 10)) hm).le)))
  have hX := hbound hS hu hV
  have hh : U 6 = 0 := by
    by_contra hn
    have hp := lt_of_le_of_ne (hu 6).pos (Ne.symm hn)
    obtain ⟨x,hx,u,hb,hi,he⟩ := oriented hm hy hS hu 6
    norm_num [rhs,hi] at he
    have hr := hY hS x hx
    have h₀ : (y 1 + y 2) * (u 0 - U 6) ≤ 1.5 * y 0 * σ * U 6 := by
      linarith only [hX,mul_le_mul_of_nonneg_left (hb 0).2 (add_pos (hy.1 1) (hy.1 2)).le]
    have h₄ : u 4 ≤ c * U 6 := (hb 4).2.trans hV
    have ht₀ := mul_pos (mul_pos (hk 8) (hy.1 0)) (add_pos (hy.1 1) (hy.1 2))
    linarith only [congrArg (fun t => (y 1 + y 2) * t) he,
      mul_le_mul_of_nonneg_left h₀ (mul_nonneg (hk 8).le (hS.nonneg x hx 6)),
      mul_le_mul_of_nonneg_left hr (mul_pos (mul_pos (mul_pos (hk 8) (hy.1 0))
        (zero_lt_one.trans_le hσ)) hp).le,
      mul_le_mul_of_nonneg_left h₄ ht₀.le,mul_pos ht₀ hp,mul_lt_mul_of_pos_right hsmall hp]
  have hz : M 5 = 0 := by
    obtain ⟨x,hx,he⟩ := (h 5).attained
    exact le_antisymm (he.ge.trans (((hu 6).bound x hx).trans_eq hh)) (h 5).pos
  obtain ⟨ha,hz',ht,hv,hd⟩ := comparison hk hm hy hS h (cycle_bounds hk hm)
  rw [hz,mul_zero] at ha hz' ht hv hd
  apply recover hk hm hy hS hw
  intro i
  apply abs_nonpos_iff.mp
  apply ((h i).bound w hw).trans
  fin_cases i <;> norm_num <;> first | assumption | exact hz.le


/-- The total regulator pool is an upper bound on free output. -/
theorem cycle_close (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hy : Growth.PositiveSteady k m E R y) {σ : ℝ} (hσ : 1 ≤ σ)
    (hbound : ∀ {S : Set State} {U : Filters.Index → ℝ}, Core k m E R S →
      (∀ i, Peak S (obs y i) (U i)) →
      U 4 ≤ (cycleRate k m + k 10) / m * U 6 →
      (y 1 + y 2) * (U 0 - U 6) ≤ 1.5 * y 0 * σ * U 6)
    (hf : (1.5 * σ * R + (y 1 + y 2) * ((cycleRate k m + k 10) / m)) * y 7 < y 6 * (y 1 + y 2)) :
    Global k m E R := by
  apply peak_close hk hm hE hR hy hσ (Y := R) _ hbound
  · linarith only [hf,mul_pos (hy.1 7) (add_pos (hy.1 1) (hy.1 2))]
  intro S hS x hx
  have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  linarith only [ht,hS.nonneg x hx 4,hS.nonneg x hx 5,hS.nonneg x hx 7]

/-- At a complex peak, the combined pool suffices to close the comparison. -/
theorem cycle_return (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hy : Growth.PositiveSteady k m E R y) (ha : k 0 ≤ k 3 + k 4)
    (hz' : 0.9 * E ≤ (y 1 + y 2))
    (hr₀ : E ≤ 0.043 * y 4) {σ : ℝ} (hσ : 1 ≤ σ) (hl : 1.5 * y 7 * σ ≤ (y 1 + y 2))
    (hc : E * ((cycleRate k m + k 10) / m) ≤ 0.5 * y 4 * σ)
    (hf : (1.5 * σ * R + (y 1 + y 2) * ((cycleRate k m + k 10) / m)) * y 7 < y 6 * (y 1 + y 2)) :
    Global k m E R := by
  apply cycle_close hk hm hE hR hy hσ _ hf
  intro S U hS hu hV
  exact cycle_stock hk hm hy hS hu ha hz' hr₀ hσ hl (by
    linarith only [mul_le_mul_of_nonneg_left hV hE.le,mul_le_mul_of_nonneg_right hc (hu 6).pos])

/-- Global convergence via load and flux of the combined free and ATP-bound pool. -/
theorem cycle_flux (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (ha : k 0 ≤ k 3 + k 4)
    (hr' : 35 * E ≤ R) (hl : 0.20 * R ≤ y 6 + y 7) (hu : y 6 + y 7 ≤ 0.30 * R)
    (hz : 0.9 * E ≤ y 1 + y 2)
    (hf : 9 * (cycleRate k m + k 10) * y 7 ≤ m * (y 6 + y 7)) :
    Global k m E R := by
  have ht := equilibrium_totals hm y hy.2
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun ht 0
  have hr : y 4 + y 5 + y 6 + y 7 = R := congrFun ht 1
  have hs : y 1 + y 2 + y 7 ≤ E := by linarith only [he,hy.1 0,hy.1 3,hy.1 5]
  have h₁ : 2 * R ≤ 3 * y 4 := by
    linarith only [hu,hE,hr',hr,he,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]
  let σ := E / (10 * y 7)
  let w := (cycleRate k m + k 10) / m
  have hσ : σ * (10 * y 7) = E := div_mul_cancel₀ _ (mul_pos (by norm_num) (hy.1 7)).ne'
  have hw : m * w = cycleRate k m + k 10 := mul_div_cancel₀ _ hm.ne'
  have hb : w * y 7 ≤ (y 6 + y 7) / 9 := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [hf,congrArg (fun t => t * y 7) hw]
  have hR : 0 < R := by linarith only [hr',hE]
  apply cycle_return hk hm hE hR hy ha hz (by linarith only [h₁,hr',hE]) (σ := σ)
  · apply le_of_mul_le_mul_right _ (hy.1 7)
    linarith only [hσ,hz,hs]
  · linarith only [hσ,hz,hE]
  · apply le_of_mul_le_mul_right _ (hy.1 7)
    linarith only [mul_le_mul_of_nonneg_left hb hE.le,congrArg (fun t => t * y 4) hσ,
      mul_le_mul_of_nonneg_left hu hE.le,mul_le_mul_of_nonneg_left h₁ hE.le]
  have hd : 0.15 * R < 0.9 * (y 6 - (y 6 + y 7) / 9) := by
    linarith only [hl,hs,hz,hR,hr']
  linarith only [mul_lt_mul_of_pos_right hd hE,congrArg (fun t => R * t) hσ,
    mul_le_mul_of_nonneg_left hb (add_pos (hy.1 1) (hy.1 2)).le,
    mul_le_mul_of_nonneg_right hz (show 0 ≤ y 6 - (y 6 + y 7) / 9 by
      linarith only [hd,hR])]

/-- Compare supply including the time spent in the ATP-loaded state with
replacement of OmpR-P lost to growth. -/
theorem cycle_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (ha : k 0 ≤ k 3 + k 4)
    (hr : 35 * E ≤ R) (hl : 0.20 * R ≤ y 6 + y 7) (hu : y 6 + y 7 ≤ 0.30 * R)
    (hf : 9 * cycleRate k m * E ≤ 10 * m * (y 6 + y 7)) :
    Global k m E R := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hs : y 1 + y 2 + y 7 ≤ E := by linarith only [he,hy.1 0,hy.1 3,hy.1 5]
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  norm_num [envz_field] at h₃ h₅
  have hc := cycle_positive hk hm
  have hi : k 10 * y 7 + m * (y 6 + y 7) ≤ cycleRate k m * (y 1 + y 2) := by
    linarith only [cycle_balance hk hm hy,GrowingPair.flux hy,h₃,h₅,
      mul_pos hm (add_pos (hy.1 3) (hy.1 5))]
  apply cycle_flux hk hm hE hy ha hr hl hu
  · apply le_of_mul_le_mul_left _ hc
    linarith only [hi,hf,mul_pos (hk 10) (hy.1 7)]
  linarith only [hi,hf,mul_le_mul_of_nonneg_left hs hc.le]

end LeanTheory.CRN.Design.Critical.Driven
