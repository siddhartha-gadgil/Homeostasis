/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenMixedFamily

/-! # Charging sensor return to losses at ADP capture -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}

/-- An open-chain gain from regulator error and ADP sensor error to donor error. -/
theorem Mix.return_gain (q : Mix k m y n γ θ j l w β)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hn : 0 < n) {P V : ℝ} (hp : ∀ x ∈ S, x 3 ≤ P)
    (hv : ∀ x ∈ S, |x 4 - y 4| ≤ V) :
    y 0 * (M 3 - (2 * n + 1) * (P * V / y 4)) ≤ (y 3 + y 5) * (M 0 + M 6) := by
  let L := k 5 * y 4 + k 6 + k 7 + m
  let g := k 7 * (k 5 * y 4) / L
  let W := P * V / y 4
  have hL : 0 < L := add_pos (add_pos (add_pos (mul_pos (hk 5) (hy.1 4)) (hk 6)) (hk 7)) hm
  have hg : 0 < g := div_pos (mul_pos (hk 7) (mul_pos (hk 5) (hy.1 4))) hL
  obtain ⟨x,hx,u,hu,hi,he⟩ := oriented hm hy hS h 1
  obtain ⟨z,hz,v,hv',hi',he'⟩ := oriented hm hy hS h 2
  have hw : 0 ≤ W := div_nonneg (mul_nonneg ((hS.nonneg x hx 3).trans (hp x hx))
    ((abs_nonneg _).trans (hv x hx))) (hy.1 4).le
  norm_num [rhs,hi] at he
  norm_num [rhs,hi'] at he'
  have ht : (k 3 + k 4 + m) * M 2 ≤ k 2 * M 1 := by
    linarith only [he',mul_le_mul_of_nonneg_left (hv' 1).2 (hk 2).le]
  have hc : k 7 * M 5 ≤ g * (M 3 + W) := (free_input hk hm hy hS h hp hv).1
  have hd : (m + g) * M 3 ≤ k 4 * M 2 + g * W := cascade_gain hk hm hy hS h hp hv
  have hb : k 1 * M 1 ≤ k 0 * (M 0 + M 6) + 2 * g * W := by
    linarith only [he,ht,hc,hd,mul_le_mul_of_nonneg_left (hu 0).2 (hk 0).le,
      mul_le_mul_of_nonneg_left (hu 6).1 (hk 0).le,mul_le_mul_of_nonneg_left (hu 2).2 (hk 3).le,
      mul_le_mul_of_nonneg_left (hu 5).2 (hk 7).le,mul_nonneg hm.le (h 1).pos,
      mul_nonneg hm.le (h 2).pos,mul_nonneg hm.le (h 3).pos]
  have hγ : 0 < γ := pos_of_mul_pos_left (q.hg.symm ▸ hk 4 : 0 < γ * (k 3 + k 4 + m))
    (add_pos (add_pos (hk 3) (hk 4)) hm).le
  have h₁ : k 4 * M 2 ≤ n * (k 0 * (M 0 + M 6) + 2 * g * W) := by
    linarith only [mul_le_mul_of_nonneg_left ht hγ.le,mul_le_mul_of_nonneg_left hb hn.le,
      congrArg (fun t => t * M 1) q.hn,congrArg (fun t => t * M 2) q.hg]
  have h₂ : (m + g) * (M 3 - (2 * n + 1) * W) ≤ n * k 0 * (M 0 + M 6) := by
    linarith only [hd,h₁,mul_nonneg (mul_pos hn hm).le hw,mul_nonneg hm.le hw]
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  norm_num [envz_field] at h₃ h₅
  have hj : g * (y 3 + y 5) = k 7 * y 5 := by
    unfold g
    rw [div_mul_eq_mul_div,div_eq_iff hL.ne']
    unfold L
    linarith only [congrArg (fun t => k 7 * t) h₅]
  have h₄ : n * k 0 * y 0 ≤ (m + g) * (y 3 + y 5) := by
    have h₀ := q.stock (E := E) (R := R) y
    rw [show velocity k m E R y = 0 from funext hy.2,show mixed n γ θ j l 0 = 0 by
      simp [mixed]] at h₀
    linarith only [h₀,h₃,h₅,q.flux,hj,mul_pos (mul_pos hn hm) (add_pos (hy.1 0) (hy.1 7))]
  apply le_of_mul_le_mul_left _ (add_pos hm hg)
  change _ * (y 0 * (M 3 - (2 * n + 1) * W)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left h₂ (hy.1 0).le,
    mul_le_mul_of_nonneg_right h₄ (add_nonneg (h 0).pos (h 6).pos)]

end LeanTheory.CRN.Design.Critical.Driven
