/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenMixedOutput

/-! # Convergence without a comparison between donor and ATP supply pools -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}

/-- Convergence when ADP-bound EnvZ dominates and productive capture
is fast relative to ADP binding. No restriction on the donor split. -/
theorem mixed_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hr : 35 * E ≤ R)
    (hl : 0.24 * R ≤ y 6 + y 7) (hp : y 6 + y 7 ≤ 0.30 * R)
    (ha : E ≤ 1.01 * y 0) (hn : 500 ≤ loadRatio k m) :
    Global k m E R := by
  let n := loadRatio k m
  have hn₀ : 0 < n := by change 500 ≤ n at hn; linarith only [hn]
  have b := band_of hm hy hr hl hp ha
  have hR : 0 < R := by linarith only [hr,hE]
  rcases le_total (n * m) (k 10) with ho|ho
  case inr =>
    apply Copy.Center.Facet.transfer hk hm hE hy hr hl hp
      (by linarith only [b.ha,hy.1 0])
    have hF : k 4 * y 2 = n * ((k 0 + m) * y 0 + m * y 7) := (load_eq hk hm hy).2.2.1
    have h₃ := hy.2 3
    have h₅ := hy.2 5
    norm_num [envz_field] at h₃ h₅
    have hu : y 3 + y 5 ≤ 0.01 * y 0 := by
      have hd := b.da
      unfold outside at hd
      linarith only [hd,hy.1 1,hy.1 2]
    have hn' : 1 ≤ n := by change 500 ≤ n at hn; linarith only [hn]
    linarith only [hF,h₃,h₅,mul_le_mul_of_nonneg_right ho (hy.1 7).le,
      mul_le_mul_of_nonneg_left b.ha (mul_pos hn₀ hm).le,mul_le_mul_of_nonneg_left hu hm.le,
      mul_le_mul_of_nonneg_right hn' (mul_pos hm (hy.1 0)).le,
      mul_pos (mul_pos hn₀ (hk 0)) (hy.1 0),mul_pos (mul_pos hn₀ hm) (hy.1 7),
      mul_pos (mul_pos hn₀ hm) (hy.1 0)]
  obtain ⟨γ,θ,j,l,w,β,q⟩ := mixing hk hm hy
  apply global_of_attractor hk hm hE hR y hy
  intro S hS _ v hv
  obtain ⟨M,h⟩ := peaks_exist hS ⟨v,hv⟩ y
  obtain ⟨U,hu⟩ := peaks hS ⟨v,hv⟩ y
  have hh : U 6 = 0 := by
    by_contra hnz
    have h₆ := lt_of_le_of_ne (hu 6).pos (Ne.symm hnz)
    have hd : 0 < 0.8 * outside y := mul_pos (by norm_num) b.d
    have hc : 0 < 5 * outside y := mul_pos (by norm_num) b.d
    have ht : 0 < 0.02 * y 0 := mul_pos (by norm_num) (hy.1 0)
    let B := max (max (U 0 / (0.8 * outside y)) (U 4 / productPool y))
      (max (U 5 / (5 * outside y)) (U 6 / (0.02 * y 0)))
    have hB : 0 < B := (div_pos h₆ ht).trans_le ((le_max_right _ _).trans (le_max_right _ _))
    have e : Errors y U B := by
      constructor
      · rw [mul_comm _ B,← div_le_iff₀ hd]
        exact (le_max_left _ _).trans (le_max_left _ _)
      · rw [mul_comm _ B,← div_le_iff₀ b.p]
        exact (le_max_right _ _).trans (le_max_left _ _)
      · rw [mul_comm _ B,← div_le_iff₀ hc]
        exact (le_max_left _ _).trans (le_max_right _ _)
      rw [mul_comm _ B,← div_le_iff₀ ht]
      exact (le_max_right _ _).trans (le_max_right _ _)
    have hP (x) (hx : x ∈ S) : x 3 ≤ 1.5 * outside y := by
      apply le_trans _ (q.reserve hk hm hE hy hS hr hl hp ha hn ho hx)
      linarith only [hS.nonneg x hx 1,hS.nonneg x hx 2,hS.nonneg x hx 5]
    have hx := q.stock_error e b hB hk hm hy hS hu hP hn
    have hy' := q.output_error e b hB hk hm hy hS hu hP
    have hc' := (e.donor b hB hk hm hy hS hu hP).2.1
    have ht' := e.removal b hB hk hm hy hS hu
    apply lt_irrefl B
    exact max_lt (max_lt ((div_lt_iff₀ hd).mpr (by rw [mul_comm B]; exact hx))
      ((div_lt_iff₀ b.p).mpr (by rw [mul_comm B]; exact hy')))
      (max_lt ((div_lt_iff₀ hc).mpr (by linarith only [hc',mul_pos b.d hB]))
        ((div_lt_iff₀ ht).mpr (by rw [mul_comm B]; exact ht')))
  have hz : M 5 = 0 := by
    obtain ⟨x,hx,he⟩ := (h 5).attained
    exact le_antisymm (he.ge.trans (((hu 6).bound x hx).trans_eq hh)) (h 5).pos
  obtain ⟨ha,hz',ht,hv₀,hd⟩ := comparison hk hm hy hS h (recycle_bounds hk hm hy)
  rw [hz,mul_zero] at ha hz' ht hv₀ hd
  apply recover hk hm hy hS hv
  intro i
  apply abs_nonpos_iff.mp
  apply ((h i).bound v hv).trans
  fin_cases i <;> norm_num <;> first | assumption | exact hz.le

end LeanTheory.CRN.Design.Critical.Driven
