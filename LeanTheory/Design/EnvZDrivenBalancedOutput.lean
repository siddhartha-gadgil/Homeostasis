/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenBalanced

/-! # Regulator error from a stationary combined balance -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}
variable {s δ D : ℝ}

/-- At a stationary value of the balance, a large regulator
displacement would force all three terms to have the same sign. -/
theorem BalanceRow.stationary_bound (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    {x : State} (hx : x ∈ S)
    (hz : balancedRow n γ θ j l β s δ (velocity k m E R x) = 0)
    (h₃ : M 3 ≤ 4 * D) (h₅ : M 5 ≤ 4 * D) (h₆ : M 6 ≤ 4 * D) :
    |obs y 4 x| ≤ 4 * D := by
  rw [q.drift R x (congrFun (hS.totals x hx) 0)] at hz
  have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  have hr' : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have a := abs_le.mp (((h 3).bound x hx).trans h₃)
  have b := abs_le.mp (((h 5).bound x hx).trans h₅)
  have c := abs_le.mp (((h 6).bound x hx).trans h₆)
  have hi := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg q.hs q.ht) q.hj) (hk 5).le)
    (hS.nonneg x hx 3)
  have hj := mul_nonneg (mul_nonneg q.hd (hk 8).le) (hS.nonneg x hx 0)
  norm_num [obs,Filters.read] at a b c ⊢
  rw [abs_le]
  constructor <;> by_contra! h'
  · have hv : x 3 + x 5 + x 6 + x 7 - (y 3 + y 5 + y 6 + y 7) < 0 := by
      linarith only [a.2,h']
    linarith only [hz,mul_nonneg hi (show 0 ≤ x 4 - y 4 by linarith only [hr,hr',b.2,h']),
      mul_nonpos_of_nonneg_of_nonpos hj (show x 6 - y 6 ≤ 0 by linarith only [c.1,h']),
      mul_neg_of_pos_of_neg hm hv]
  have hv : 0 < x 3 + x 5 + x 6 + x 7 - (y 3 + y 5 + y 6 + y 7) := by
    linarith only [a.1,h']
  linarith only [hz,mul_nonpos_of_nonneg_of_nonpos hi
      (show x 4 - y 4 ≤ 0 by linarith only [hr,hr',b.1,h']),
    mul_nonneg hj (show 0 ≤ x 6 - y 6 by linarith only [c.2,h']),mul_pos hm hv]

/-- Interpolation keeps the nucleotide contrast intact. -/
theorem BalanceRow.correction_bound (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) {J : ℝ} (hJ : 7 * D ≤ J)
    (h : ∀ i, Peak S (obs y i) (M i)) {x : State} (hx : x ∈ S)
    (hc : |γ * obs y 2 x - n * obs y 0 x| ≤ M 2 + n * M 6)
    (hY : M 3 ≤ 3 * D) (hC : M 5 ≤ 4 * D) (hT : M 2 ≤ 4 * D)
    (hn : M 2 + n * M 6 + 3 * D ≤ J) :
    |balancedRow n γ θ j l β s δ x - balancedRow n γ θ j l β s δ y - obs y 4 x| ≤
      J + δ * M 6 := by
  have hD : 0 ≤ D := by linarith only [(h 3).pos,hY]
  have h₃ := ((h 3).bound x hx).trans hY
  have h₅ := ((h 5).bound x hx).trans hC
  have h₂ := ((h 2).bound x hx).trans hT
  have hl : l ≤ 1 - θ := by
    apply le_of_mul_le_mul_right _ (hk 4)
    linarith only [q.wt,q.hw,mul_nonneg q.hl (hk 3).le,mul_nonneg q.hl hm.le]
  have hL : |l * obs y 2 x| ≤ (1-θ) * (4 * D) := by
    rw [abs_mul,abs_of_nonneg q.hl]
    exact mul_le_mul hl h₂ (abs_nonneg _) (sub_nonneg.mpr q.t1)
  have hv : |(1-θ) * obs y 3 x + θ * j * obs y 5 x + l * obs y 2 x| ≤ J := by
    have hi := (abs_add_le _ _).trans (add_le_add (abs_add_le ((1-θ)*obs y 3 x)
      (θ*j*obs y 5 x)) hL)
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr q.t1),abs_mul (θ*j),
      abs_of_nonneg (mul_nonneg q.ht q.hj)] at hi
    linarith only [hi,mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr q.t1),
      mul_le_mul_of_nonneg_left h₅ (mul_nonneg q.ht q.hj),
      mul_le_mul_of_nonneg_left q.j1 (mul_nonneg q.ht hD),
      mul_nonneg q.ht hD,hJ]
  have hw : |obs y 3 x + (γ * obs y 2 x - n * obs y 0 x)| ≤ J := by
    apply (abs_add_le _ _).trans
    linarith only [h₃,hc,hn]
  have he : balancedRow n γ θ j l β s δ x - balancedRow n γ θ j l β s δ y - obs y 4 x =
      s * ((1-θ)*obs y 3 x + θ*j*obs y 5 x + l*obs y 2 x) +
      (1-s) * (obs y 3 x + (γ*obs y 2 x - n*obs y 0 x)) - δ*obs y 6 x := by
    norm_num [balancedRow,residual,mixed,obs,Filters.read]
    ring
  rw [he]
  apply (abs_sub _ _).trans
  apply add_le_add _ (by rw [abs_mul,abs_of_nonneg q.hd]
                         exact mul_le_mul_of_nonneg_left ((h 6).bound x hx) q.hd)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg q.hs,abs_mul,abs_of_nonneg (sub_nonneg.mpr q.s1)]
  linarith only [mul_le_mul_of_nonneg_left hv q.hs,
    mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr q.s1)]


/-- A peak of the combined observable controls the output peak. -/
theorem BalanceRow.general_peak (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    {J : ℝ} (hJ : 7 * D ≤ J)
    (hc : ∀ x ∈ S, |γ * obs y 2 x - n * obs y 0 x| ≤ M 2 + n * M 6)
    (hY : M 3 ≤ 3 * D) (hC : M 5 ≤ 4 * D) (hH : M 6 ≤ D)
    (hT : M 2 ≤ 4 * D) (hn : M 2 + n * M 6 + 3 * D ≤ J) :
    M 4 ≤ 4 * D + 2 * J + 2 * δ * M 6 := by
  let L := balancedRow n γ θ j l β s δ
  obtain ⟨x,hx,hx'⟩ := (h 4).attained
  obtain ⟨u,hu,hu',hs⟩ := test_linear hS hx y L
      (by unfold L balancedRow residual mixed; fun_prop) (by
    intro g z h
    have h' := hasDerivAt_pi.mp h
    have hv := (((((h' 6).add (h' 7)).sub ((h' 7).const_mul β)).add
      (((h' 3).add (h' 5)).const_mul (1-θ))).add ((h' 5).const_mul (θ*j))).add
      ((h' 2).const_mul l)
    have hw := (((((h' 3).add (h' 5)).sub ((h' 5).const_mul j)).const_mul θ).add
      ((h' 2).const_mul (γ-l))).sub (((h' 0).add (h' 7)).const_mul n)
    exact (hv.add (hw.const_mul (1-s))).add ((h' 7).const_mul (β-δ)))
  have hD : 0 ≤ D := by linarith only [hY,(h 3).pos]
  have hv := q.stationary_bound hk hm hy hS h hu hs
    (by linarith only [hD,hY]) hC (by linarith only [hD,hH])
  have corr (v) (h' : v ∈ S) : |L v - L y - obs y 4 v| ≤ J + δ * M 6 :=
    q.correction_bound hk hm hJ h h' (hc v h') hY hC hT hn
  have ax := abs_sub (L x - L y) (L x - L y - obs y 4 x)
  rw [sub_sub_cancel,hx'] at ax
  have au := abs_add_le (L u - L y - obs y 4 u) (obs y 4 u)
  rw [sub_add_cancel] at au
  linarith only [ax,au,hu',hv,corr x hx,corr u hu]

/-- A peak of the combined observable controls the output peak. -/
theorem BalanceRow.output_peak (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    {J : ℝ} (hJ : 7 * D ≤ J)
    (ha : k 3 + k 4 ≤ k 0)
    (hY : M 3 ≤ 3 * D) (hC : M 5 ≤ 4 * D) (hH : M 6 ≤ D)
    (hn : (1 + n) * M 6 + 6 * D ≤ J) :
    M 4 ≤ 4 * D + 2 * J + 2 * δ * M 6 := by
  obtain ⟨ht,_,hc⟩ := q.contrast_bound hk hm hy hS h ha
  exact q.general_peak hk hm hy hS h hJ hc hY hC hH
    (by linarith only [ht,hY,hH]) (by linarith only [ht,hY,hn])

end LeanTheory.CRN.Design.Critical.Driven
