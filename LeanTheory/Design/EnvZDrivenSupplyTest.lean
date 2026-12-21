/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenSupplyFamily

/-! # Testing the sensor partition without individual sensor measurements -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

/-- Effective transfer at a conservative free regulator concentration
and a removal occupancy test at the largest allowed output suffice. -/
theorem residence_test {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (hlow : 0.24 * R ≤ y 6 + y 7)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hρd : ρ * (k 0 + m) ≤ k 3 + k 4 + m)
    (hd : 99 * (k 2 * k 4 / (k 3 + k 4 + m + ρ * k 2)) ≤
      m + k 7 * (k 5 * (0.67 * R)) / (k 5 * (0.67 * R) + k 6 + k 7 + m))
    (hc : k 8 * (0.30 * R) ≤ 0.018 * (k 9 + k 10 + m)) :
    Global k m E R := by
  have ht := equilibrium_totals hm y hy.2
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun ht 0
  have hr' : y 4 + y 5 + y 6 + y 7 = R := congrFun ht 1
  have hR : 0 < R := by linarith only [hr,hE]
  have hl : 0.67 * R ≤ y 4 := by
    linarith only [hr,hr',he,hp,hE,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]
  have h₂ := hy.2 2
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  have h₇ := hy.2 7
  norm_num [envz_field] at h₂ h₃ h₅ h₇
  apply residence_partition hk hm hE hy hr hp hlow hρ hρ' hρd
  · let L := k 5 * y 4 + k 6 + k 7 + m
    let g := k 7 * (k 5 * y 4) / L
    have hL : 0 < L := add_pos (add_pos (add_pos (mul_pos (hk 5) (hy.1 4)) (hk 6)) (hk 7)) hm
    have hg : 0 < g := div_pos (mul_pos (hk 7) (mul_pos (hk 5) (hy.1 4))) hL
    have hg' : k 7 * (k 5 * (0.67 * R)) / (k 5 * (0.67 * R) + k 6 + k 7 + m) ≤ g := by
      unfold g
      rw [div_le_div_iff₀ (add_pos (add_pos (add_pos
        (mul_pos (hk 5) (mul_pos (by norm_num) hR)) (hk 6)) (hk 7)) hm) hL]
      unfold L
      linarith only [mul_le_mul_of_nonneg_left hl (mul_pos (mul_pos (hk 7) (hk 5))
        (add_pos (add_pos (hk 6) (hk 7)) hm)).le]
    have hi : g * (y 3 + y 5) = k 7 * y 5 := by
      unfold g
      rw [div_mul_eq_mul_div,div_eq_iff hL.ne']
      unfold L
      linarith only [congrArg (fun t => k 7 * t) h₅]
    have hj : (m + g) * (y 3 + y 5) = k 4 * y 2 := by linarith only [hi,h₃,h₅]
    have hf : k 2 * k 4 / (k 3 + k 4 + m + ρ * k 2) *
        (y 1 + ρ * y 2) = k 4 * y 2 := by
      rw [div_mul_eq_mul_div,div_eq_iff (add_pos_of_pos_of_nonneg
        (add_pos (add_pos (hk 3) (hk 4)) hm) (mul_nonneg hρ (hk 2).le)).ne']
      linarith only [congrArg (fun t => k 4 * t) h₂]
    apply le_of_mul_le_mul_left _ (add_pos hm hg)
    linarith only [hj,hf,mul_le_mul_of_nonneg_right (hd.trans
      (add_le_add_right hg' m)) (add_nonneg (hy.1 1).le (mul_nonneg hρ (hy.1 2).le))]
  apply le_of_mul_le_mul_left _ (add_pos (add_pos (hk 9) (hk 10)) hm)
  linarith only [h₇,mul_le_mul_of_nonneg_right hc (hy.1 0).le,
    mul_le_mul_of_nonneg_left hp (mul_pos (hk 8) (hy.1 0)).le,
    mul_pos (mul_pos (hk 8) (hy.1 0)) (hy.1 7)]

/-- Effective transfer at a conservative free regulator concentration
and a removal occupancy test at the largest allowed output suffice. -/
theorem supply_test {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (hlow : 0.24 * R ≤ y 6 + y 7)
    (hd : 99 * (k 2 * k 4 / (k 3 + k 4 + m)) ≤
      m + k 7 * (k 5 * (0.67 * R)) / (k 5 * (0.67 * R) + k 6 + k 7 + m))
    (hc : k 8 * (0.30 * R) ≤ 0.018 * (k 9 + k 10 + m)) :
    Global k m E R := by
  exact residence_test hk hm hE hy hr hp hlow (ρ := 0) le_rfl zero_le_one
    (by rw [zero_mul]; exact (add_pos (add_pos (hk 3) (hk 4)) hm).le)
    (by simpa using hd) hc

end LeanTheory.CRN.Design.Critical.Driven
