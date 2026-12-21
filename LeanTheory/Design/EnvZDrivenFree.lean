/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenCapture

/-! # A return estimate using free EnvZ -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {S : Set State} {y : State}

/-- Use steady capture to absorb the part of the stock gain due to dilution of h. -/
theorem free_stock (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    {M : Row → ℝ} (h : ∀ i, Peak S (value k y i) (M i))
    {U : Filters.Index → ℝ} (hu : ∀ i, Peak S (obs y i) (U i))
    {c : ℝ} (hc : c = (productive k + k 10) / m) (hl : 4 * c * y 7 ≤ y 1) :
    y 1 * (U 0 - U 6) ≤ 4 * y 0 * c * U 6 ∧ U 4 ≤ c * U 6 := by
  obtain ⟨_,_,ht,hv,_⟩ := comparison hk hm hy hS h (flat hk hm)
  have hh : M 5 = U 6 := by
    obtain ⟨x,hx,he⟩ := (h 5).attained
    obtain ⟨w,hw,he'⟩ := (hu 6).attained
    apply le_antisymm (he.ge.trans ((hu 6).bound x hx))
    exact he'.ge.trans ((h 5).bound w hw)
  rw [hh,← hc] at ht hv
  have h₄ : U 4 ≤ c * U 6 := by
    obtain ⟨x,hx,he⟩ := (hu 4).attained
    exact he.ge.trans (((h 3).bound x hx).trans hv)
  have h₃ : U 3 ≤ 2 * c * U 6 := by
    obtain ⟨x,hx,he⟩ := (hu 3).attained
    have h₂ : |obs y 3 x + obs y 4 x| ≤ c * U 6 := ((h 2).bound x hx).trans ht
    have h' := abs_le.mp (((hu 4).bound x hx).trans h₄)
    rw [← he,abs_le]
    constructor <;> linarith only [h'.1,h'.2,(abs_le.mp h₂).1,(abs_le.mp h₂).2]
  have h₀ := hy.2 0
  have h₇ := hy.2 7
  norm_num [envz_field] at h₀ h₇
  have ha : k 1 * y 1 = (k 0 + m) * y 0 + m * y 7 := by linarith only [h₀,h₇]
  refine ⟨?_,h₄⟩
  apply le_of_mul_le_mul_left _ (add_pos (hk 0) hm)
  linarith only [mul_le_mul_of_nonneg_left (stock_release hk hm hy hS hu) (hy.1 1).le,
    mul_le_mul_of_nonneg_left h₃ (mul_pos (hk 1) (hy.1 1)).le,
    congrArg (fun t => t * c * U 6) ha,mul_le_mul_of_nonneg_right hl
      (mul_nonneg hm.le (hu 6).pos)]


/-- Free sensor test with no comparison between h and free ADP-loaded sensor. -/
theorem free_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hy : Growth.PositiveSteady k m E R y)
    (hf : (4 * R + y 1) * ((productive k + k 10) / m) * y 7 < y 6 * y 1) :
    Global k m E R := by
  let c := (productive k + k 10) / m
  have hq : 0 < productive k := div_pos (mul_pos (hk 2) (hk 4)) (add_pos (hk 3) (hk 4))
  have hc : 0 < c := div_pos (add_pos hq (hk 10)) hm
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hl : 4 * c * y 7 ≤ y 1 := by
    apply le_of_mul_le_mul_left _ hR
    linarith only [hf,mul_pos (mul_pos (hy.1 1) hc) (hy.1 7),
      mul_le_mul_of_nonneg_right (show y 6 ≤ R by linarith only [ht,hy.1 4,hy.1 5,hy.1 7])
        (hy.1 1).le]
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  have hK := add_pos (add_pos (hk 9) (hk 10)) hm
  have hsmall : (4 * R + y 1) * c * k 8 * y 0 < (k 9 + k 10 + m) * y 1 := by
    apply lt_of_mul_lt_mul_right _ (hy.1 6).le
    linarith only [mul_lt_mul_of_pos_left hf hK,
      congrArg (fun t => (4 * R + y 1) * c * t) h₇]
  apply global_of_attractor hk hm hE hR y hy
  intro S hS _ w hw
  obtain ⟨M,h⟩ := peaks_exist hS ⟨w,hw⟩ y
  obtain ⟨U,hu⟩ := peaks hS ⟨w,hw⟩ y
  obtain ⟨hX,hV⟩ := free_stock hk hm hy hS h hu rfl hl
  have hh : U 6 = 0 := by
    by_contra hn
    have hp := lt_of_le_of_ne (hu 6).pos (Ne.symm hn)
    obtain ⟨x,hx,u,hb,hi,he⟩ := oriented hm hy hS hu 6
    norm_num [rhs,hi] at he
    have hr : x 6 ≤ R := by
      have ht' : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
      linarith only [ht',hS.nonneg x hx 4,hS.nonneg x hx 5,hS.nonneg x hx 7]
    have h₀ : y 1 * (u 0 - U 6) ≤ 4 * y 0 * c * U 6 := by
      linarith only [hX,mul_le_mul_of_nonneg_left (hb 0).2 (hy.1 1).le]
    have h₄ : u 4 ≤ c * U 6 := (hb 4).2.trans hV
    have ht₀ := mul_pos (mul_pos (hk 8) (hy.1 0)) (hy.1 1)
    linarith only [congrArg (fun t => y 1 * t) he,
      mul_le_mul_of_nonneg_left h₀ (mul_nonneg (hk 8).le (hS.nonneg x hx 6)),
      mul_le_mul_of_nonneg_left hr (mul_pos (mul_pos (mul_pos (hk 8) (hy.1 0)) hc) hp).le,
      mul_le_mul_of_nonneg_left h₄ ht₀.le,mul_pos ht₀ hp,mul_lt_mul_of_pos_right hsmall hp]
  have hz : M 5 = 0 := by
    obtain ⟨x,hx,he⟩ := (h 5).attained
    exact le_antisymm (he.ge.trans (((hu 6).bound x hx).trans_eq hh)) (h 5).pos
  obtain ⟨ha,hz',ht,hv,hd⟩ := comparison hk hm hy hS h (flat hk hm)
  rw [hz,mul_zero] at ha hz' ht hv hd
  apply recover hk hm hy hS hw
  intro i
  apply abs_nonpos_iff.mp
  apply ((h i).bound w hw).trans
  fin_cases i <;> norm_num <;> first | assumption | exact hz.le

end LeanTheory.CRN.Design.Critical.Driven
