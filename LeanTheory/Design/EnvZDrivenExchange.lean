/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenCascadeExample

/-! # One combined occupancy test with a chemical rate comparison -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

/-- At the stimulated output scale ADP release can replace the second occupancy test. -/
theorem stimulated_exchange {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hr : 35 * E ≤ R)
    (hl : 0.24 * R ≤ y 6 + y 7) (hp : y 6 + y 7 ≤ 0.30 * R)
    (hf : k 4 ≤ 6.8 * k 0)
    (ha : 34 * (y 7 + 2 * (y 3 + y 5)) ≤ y 0) :
    Global k m E R := by
  rcases le_total (20 * (y 3 + y 5)) (y 1 + y 2) with hs|hs
  · exact stimulated_cascade hk hm hE hy hr hl hp hs ha
  apply Copy.Center.Facet.catalytic hk hm hE hy hr (by linarith only [hl,hr]) hp
    (by linarith only [ha,hy.1 3,hy.1 5,hy.1 7])
  left
  have h₀ := hy.2 0
  have h₂ := hy.2 2
  have h₇ := hy.2 7
  norm_num [envz_field] at h₀ h₂ h₇
  have hi : k 1 * y 1 = (k 0 + m) * y 0 + m * y 7 := by linarith only [h₀,h₇]
  have hα : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
    (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
  have hb : (k 0 + m) * (Sensor.ratio k * y 0) ≤ productive k * y 1 := by
    linarith only [congrArg (fun t => Sensor.ratio k * t) hi,
      congrArg (fun t => t * y 1) (supply hk),mul_pos (mul_pos hm (hy.1 7)) hα]
  have hq : productive k * y 1 ≤ (k 4 + m) * y 2 := by
    unfold productive
    rw [div_mul_eq_mul_div,div_le_iff₀ (add_pos (hk 3) (hk 4))]
    linarith only [congrArg (fun z => k 4 * z) h₂,mul_pos (mul_pos hm (hy.1 2)) (hk 3)]
  have ht : 6.8 * y 2 ≤ 2 * y 0 := by linarith only [ha,hs,hy.1 1,hy.1 7]
  apply le_of_mul_le_mul_right _ (hy.1 0)
  apply le_of_mul_le_mul_left _ (add_pos (hk 0) hm)
  linarith only [hb,hq,mul_le_mul_of_nonneg_right hf (hy.1 2).le,
    mul_le_mul_of_nonneg_left ht (add_pos (hk 0) hm).le,mul_pos hm (hy.1 2)]

end LeanTheory.CRN.Design.Critical.Driven
