/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenCombined

/-! # Transfer filter relative to the stationary sensor split -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}

/-- The transfer complex is driven by the donor stock and the free
regulator error. Use instantaneous sensor and steady regulator. -/
theorem free_input (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i)) {P : ℝ} (hp : ∀ x ∈ S, x 3 ≤ P)
    {V : ℝ} (hv₀ : ∀ x ∈ S, |x 4 - y 4| ≤ V) :
    let L := k 5 * y 4 + k 6 + k 7 + m
    let g := k 7 * (k 5 * y 4) / L
    let W := P * V / y 4
    k 7 * M 5 ≤ g * (M 3 + W) ∧
    3 * (m + g) * M 3 ≤ 5 * (k 4 * M 2 + g * W) := by
  intro L g W
  have ht := mul_pos (hk 5) (hy.1 4)
  have hL : 0 < L := add_pos (add_pos (add_pos ht (hk 6)) (hk 7)) hm
  have hg : 4 * (k 7 * (k 5 * y 4)) ≤ L ^ 2 := by
    have hs : k 5 * y 4 + k 7 ≤ L := by unfold L; linarith only [hk 6,hm]
    nlinarith only [sq_nonneg (k 5 * y 4 - k 7),mul_self_le_mul_self (add_pos ht (hk 7)).le hs]
  have hv := scaled (h 5) (k 7)
  rw [abs_of_pos (hk 7)] at hv
  let D := k 4 * M 2 + k 7 * M 5 + m * M 3
  have hd (x) (hx : x ∈ S) : |speed k m E R 3 x| ≤ D := by
    rw [equation hm hy hS x hx]
    norm_num [rhs]
    apply le_trans (abs_sub _ _)
    refine add_le_add (le_trans (abs_sub _ _) (add_le_add ?_ ?_)) ?_
    all_goals
      rw [abs_mul,abs_of_pos (by first | exact hm | apply hk)]
      apply mul_le_mul_of_nonneg_left ((h _).bound x hx) (by first | exact hm.le | exact (hk _).le)
  have he (x) (hx : x ∈ S) :
      |k 7 * speed k m E R 5 x + L * (k 7 * obs y 5 x) -
        k 7 * (k 5 * y 4) * obs y 3 x| ≤ L * (g * W) := by
    have hp := hp x hx
    have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
    have hr' : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
    have hb := hv₀ x hx
    rw [equation hm hy hS x hx]
    have hi : L * (g * W) = k 7 * k 5 * (P * V) := by
      have hrp := hy.1 4
      unfold g W
      field_simp
    rw [hi]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul hp hb (abs_nonneg _) ((hS.nonneg x hx 3).trans hp))
      (mul_pos (hk 7) (hk 5)).le)
    have hid : k 7 * k 5 * (x 3 * |x 4 - y 4|) = |k 7 * k 5 * (x 3 * (x 4 - y 4))| := by
      rw [abs_mul,abs_of_pos (mul_pos (hk 7) (hk 5)),abs_mul,abs_of_nonneg (hS.nonneg x hx 3)]
    rw [hid]
    apply le_of_eq
    congr 1
    norm_num [rhs,L,obs,Filters.read]
    linear_combination -k 7 * k 5 * y 3 * (hr - hr')
  obtain ⟨h₁,h₂⟩ := track (paired hS y 3 5 (k 7)) (h 3) hv hL
    (mul_pos (hk 7) ht).le hg hd he
  obtain ⟨x,hx,hmx,hs⟩ := at_peak hS (h 3)
  rw [equation hm hy hS x hx] at hs
  norm_num [rhs] at hs
  have hi : (m + g) * obs y 3 x =
      k 4 * obs y 2 x - (k 7 * obs y 5 x - g * obs y 3 x) := by linarith only [hs]
  have h₃ := abs_sub (k 4 * obs y 2 x) (k 7 * obs y 5 x - g * obs y 3 x)
  have hp : 0 < g := div_pos (mul_pos (hk 7) ht) hL
  rw [← hi,abs_mul,abs_of_pos (add_pos hm hp),hmx,abs_mul,abs_of_pos (hk 4)] at h₃
  unfold D at h₂
  constructor <;> linarith only [h₁,h₂ x hx,h₃,
    mul_le_mul_of_nonneg_left ((h 2).bound x hx) (hk 4).le]


/-- Separate triangle bounds for the two parts of the regulator error. -/
theorem transfer_bound (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i)) {P : ℝ} (hp : ∀ x ∈ S, x 3 ≤ P) :
    let L := k 5 * y 4 + k 6 + k 7 + m
    let g := k 7 * (k 5 * y 4) / L
    let W := P * (M 4 + M 5) / y 4
    k 7 * M 5 ≤ g * (M 3 + W) ∧
    3 * (m + g) * M 3 ≤ 5 * (k 4 * M 2 + g * W) := by
  apply free_input hk hm hy hS h hp
  intro x hx
  have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  have hr' : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hs : x 4 - y 4 = -(obs y 4 x + obs y 5 x) := by
    norm_num [obs,Filters.read]
    linarith only [hr,hr']
  rw [hs,abs_neg]
  exact (abs_add_le _ _).trans (add_le_add ((h 4).bound x hx) ((h 5).bound x hx))

/-- The full sensor total bounds the available donor. -/
theorem transit_filter (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i)) :
    let L := k 5 * y 4 + k 6 + k 7 + m
    let g := k 7 * (k 5 * y 4) / L
    let W := E * (M 4 + M 5) / y 4
    k 7 * M 5 ≤ g * (M 3 + W) ∧
    3 * (m + g) * M 3 ≤ 5 * (k 4 * M 2 + g * W) := by
  apply transfer_bound hk hm hy hS h
  intro x hx
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals x hx) 0
  have hn := hS.nonneg x hx
  linarith only [he,hn 0,hn 1,hn 2,hn 5,hn 7]

/-- Compare the donor peak to the free sensor peak by the ratio of the
steady pools. The other input accounts for varying free regulator. -/
theorem transit_split (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i)) :
    let W := E * (M 4 + M 5) / y 4
    M 5 ≤ M 3 + W ∧
    3 * M 3 ≤ 5 * ((y 3 + y 5) / y 1 * M 1 + W) ∧
    M 2 ≤ y 2 / y 1 * M 1 := by
  intro W
  let L := k 5 * y 4 + k 6 + k 7 + m
  let g := k 7 * (k 5 * y 4) / L
  obtain ⟨hc,hu⟩ := transit_filter hk hm hy hS h
  have ht := mul_pos (hk 5) (hy.1 4)
  have hL : 0 < L := add_pos (add_pos (add_pos ht (hk 6)) (hk 7)) hm
  have hg : 0 < g := div_pos (mul_pos (hk 7) ht) hL
  have h₀ : g ≤ k 7 := by
    apply (div_le_iff₀ hL).mpr
    exact mul_le_mul_of_nonneg_left (by unfold L; linarith only [hk 6,hk 7,hm]) (hk 7).le
  have he : 0 < E := by
    have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
      congrFun (equilibrium_totals hm y hy.2) 0
    linarith only [he,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  have hw : 0 ≤ W := div_nonneg (mul_nonneg he.le (add_nonneg (h 4).pos (h 5).pos)) (hy.1 4).le
  have h₂ := hy.2 2
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  norm_num [envz_field] at h₂ h₃ h₅
  have ha : M 2 ≤ y 2 / y 1 * M 1 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (hy.1 1)]
    apply le_of_mul_le_mul_left _ (add_pos (add_pos (hk 3) (hk 4)) hm)
    linarith only [mul_le_mul_of_nonneg_right (slow hk hm hy hS h).2.2.1 (hy.1 1).le,
      congrArg (fun t => t * M 1) h₂]
  have hi : g * (y 3 + y 5) = k 7 * y 5 := by
    rw [show g = _ from (rfl : g = k 7 * (k 5 * y 4) / L),div_mul_eq_mul_div,
      div_eq_iff hL.ne']
    unfold L
    linarith only [congrArg (fun t => k 7 * t) h₅]
  have hj : (m + g) * (y 3 + y 5) = k 4 * y 2 := by linarith only [hi,h₃,h₅]
  refine ⟨le_of_mul_le_mul_left (hc.trans (mul_le_mul_of_nonneg_right h₀
    (add_nonneg (h 3).pos hw))) (hk 7),?_,ha⟩
  have hb : k 4 * M 2 ≤ (m + g) * ((y 3 + y 5) / y 1 * M 1) := by
    rw [← mul_assoc,← mul_div_assoc,hj,mul_div_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left ha (hk 4).le
  apply le_of_mul_le_mul_left _ (add_pos hm hg)
  linarith only [hu,hb,mul_nonneg hm.le hw]

end LeanTheory.CRN.Design.Critical.Driven
