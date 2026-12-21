/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenStock

/-! # A global theorem using only two capture rates and dilution -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {S : Set State} {y : State}

/-- Equilibrium fluxes bound the effect of arbitrary productive ATP capture. -/
theorem equilibrium_cost (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) :
    m * y 0 * (productive k + k 10) ≤ k 1 * (R + E) * (k 10 + m) := by
  have tx := equilibrium_totals hm y hy.2
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun tx 0
  have hr : y 4 + y 5 + y 6 + y 7 = R := congrFun tx 1
  have h₀ := hy.2 0
  have h₂ := hy.2 2
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  have h₆ := hy.2 6
  have h₇ := hy.2 7
  norm_num [envz_field] at h₀ h₂ h₃ h₅ h₆ h₇
  have ha : m * y 0 ≤ k 1 * y 1 := by
    linarith only [h₀,h₇,mul_pos (hk 0) (hy.1 0),mul_pos hm (hy.1 7)]
  have hq : productive k * y 1 ≤ (k 4 + m) * y 2 := by
    unfold productive
    rw [div_mul_eq_mul_div,div_le_iff₀ (add_pos (hk 3) (hk 4))]
    linarith only [congrArg (fun z => k 4 * z) h₂,mul_pos (mul_pos hm (hy.1 2)) (hk 3)]
  have hp : productive k * y 1 ≤ k 10 * R + m * (R + E) := by
    have hh : y 7 ≤ R := by linarith [hy.1 4,hy.1 5,hy.1 6]
    have hb : y 2 + y 3 + y 5 + y 6 + y 7 ≤ R + E := by
      linarith [hy.1 0,hy.1 1,hy.1 4,hy.1 5,hy.1 7]
    linarith only [hq,h₃,h₅,h₆,h₇,mul_le_mul_of_nonneg_left hh (hk 10).le,
      mul_le_mul_of_nonneg_left hb hm.le]
  have hz : y 1 ≤ E := by linarith [hy.1 0,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  have hu : 0 < productive k := div_pos (mul_pos (hk 2) (hk 4)) (add_pos (hk 3) (hk 4))
  linarith only [mul_le_mul_of_nonneg_left hp (hk 1).le,
    mul_le_mul_of_nonneg_right ha (add_pos hu (hk 10)).le,
    mul_le_mul_of_nonneg_left hz (mul_pos (hk 1) (hk 10)).le]

/-- No ratio of totals or phosphorylation measurement is assumed.
All kinetic rates except ADP and OmpR-P capture may vary freely. -/
theorem capture_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hsmall : k 8 * k 1 * (5 * R + E) ≤ m ^ 2) : Global k m E R := by
  obtain ⟨y,hy⟩ := Growth.equilibrium_exists hk hm hE hR
  apply global_of_attractor hk hm hE hR y hy
  intro S hS _ w hw
  obtain ⟨M,h⟩ := peaks_exist hS ⟨w,hw⟩ y
  obtain ⟨U,hu⟩ := peaks hS ⟨w,hw⟩ y
  obtain ⟨hX,hV⟩ := stock_uniform hk hm hy hS h hu
  have hh : U 6 = 0 := by
    by_contra hn
    have hp := lt_of_le_of_ne (hu 6).pos (Ne.symm hn)
    obtain ⟨x,hx,u,hb,hi,he⟩ := oriented hm hy hS hu 6
    norm_num [rhs,hi] at he
    have hr : x 6 ≤ R := by
      have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
      linarith only [ht,hS.nonneg x hx 4,hS.nonneg x hx 5,hS.nonneg x hx 7]
    have h₀ : m ^ 2 * (u 0 - U 6) ≤ 4 * k 1 * (k 10 + m) * U 6 := by
      linarith only [hX,mul_le_mul_of_nonneg_left (hb 0).2 (sq_nonneg m)]
    have h₄ : m * (u 4 - U 6) ≤ (productive k + k 10) * U 6 := by
      linarith only [hV,mul_le_mul_of_nonneg_left (hb 4).2 hm.le]
    have hC := equilibrium_cost hk hm hy
    have hq := add_pos (hk 10) hm
    have hK := hk 8
    linarith only [congrArg (fun z => m ^ 2 * z) he,
      mul_le_mul_of_nonneg_left h₀ (mul_nonneg hK.le (hS.nonneg x hx 6)),
      mul_le_mul_of_nonneg_left hr (mul_pos (mul_pos (mul_pos hK (hk 1)) hq) hp).le,
      mul_le_mul_of_nonneg_left h₄ (mul_pos (mul_pos hm hK) (hy.1 0)).le,
      mul_le_mul_of_nonneg_right hC (mul_pos hK hp).le,
      mul_le_mul_of_nonneg_right hsmall (mul_pos hq hp).le,
      mul_pos (mul_pos (sq_pos_of_pos hm) (hk 9)) hp]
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
