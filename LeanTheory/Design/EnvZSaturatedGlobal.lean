/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZSaturatedTransfer

/-! # A stability criterion independent of sensor abundance -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {S : Set State} {y : State}

/-- Close the feedback loop with an upper bound on the weighted return
from the removal complex to the total phosphorylated pool. -/
theorem feedback (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    {L : ℝ} (hsmall : k 8 * k 1 * (4 * R * (k 10 + m) + L) <
      m ^ 2 * (k 9 + k 10 + m))
    (cost : ∀ {y S}, Growth.PositiveSteady k m E R y → Core k m E R S →
      ∀ {M : Row → ℝ}, (∀ i, Peak S (value k y i) (M i)) →
      ∀ {U : Filters.Index → ℝ}, (∀ i, Peak S (obs y i) (U i)) →
      m ^ 2 * y 0 * (U 4 - U 6) ≤ k 1 * L * U 6) : Global k m E R := by
  obtain ⟨y,hy⟩ := Growth.equilibrium_exists hk hm hE hR
  apply global_of_attractor hk hm hE hR y hy
  intro S hS _ w hw
  obtain ⟨M,h⟩ := peaks_exist hS ⟨w,hw⟩ y
  obtain ⟨U,hu⟩ := peaks hS ⟨w,hw⟩ y
  have hX := (stock_uniform hk hm hy hS h hu).1
  have hV := cost hy hS h hu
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
    have h₄ := mul_le_mul_of_nonneg_left (hb 4).2
      (mul_pos (sq_pos_of_pos hm) (hy.1 0)).le
    have hq := add_pos (hk 10) hm
    have hK := hk 8
    linarith only [congrArg (fun z => m ^ 2 * z) he,
      mul_le_mul_of_nonneg_left h₀ (mul_nonneg hK.le (hS.nonneg x hx 6)),
      mul_le_mul_of_nonneg_left hr (mul_pos (mul_pos (mul_pos hK (hk 1)) hq) hp).le,
      mul_le_mul_of_nonneg_left h₄ hK.le,mul_le_mul_of_nonneg_left hV hK.le,
      mul_lt_mul_of_pos_right hsmall hp]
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

/-- Retain the contribution of catalytic removal only above the dilution rate. -/
theorem saturated_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hsmall : k 8 * k 1 * (5 * R * (k 10 + m) + E * max 0 (k 10 - m)) <
      m ^ 2 * (k 9 + k 10 + m)) : Global k m E R := by
  apply feedback hk hm hE hR (L := R * (k 10 + m) + E * max 0 (k 10 - m))
  · linarith only [hsmall]
  exact fun {_ _} hy hS {_} h {_} hu => return_cost hk hm hR hy hS h hu

/-- The same threshold works for every positive sensor abundance,
including arbitrary excess of sensor over regulator. -/
theorem all_sensor_totals (hk : ∀ i, 0 < k i) (hm : 0 < m) (hR : 0 < R)
    (ho : k 10 ≤ m) (hsmall : 5 * k 8 * k 1 * R ≤ m ^ 2) :
    ∀ E, 0 < E → Global k m E R := by
  intro E hE
  apply saturated_global hk hm hE hR
  rw [max_eq_left (sub_nonpos.mpr ho)]
  linarith only [mul_le_mul_of_nonneg_right hsmall (add_pos (hk 10) hm).le,
    mul_pos (sq_pos_of_pos hm) (hk 9)]

end LeanTheory.CRN.Design.Critical.Driven
