/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenOccupancy

/-! # Flux tests with no bound on catalytic speed -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}

/-- The two small populations are compared with replacement at the
catalytic rate. Only the removal complex actually consumes phosphate. -/
theorem occupancy_pools (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (ha : k 0 ≤ k 3 + k 4)
    (hr : 3 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (hu : 20 * (y 3 + y 5) ≤ y 1 + y 2) (hh : y 7 ≤ 0.4 * (y 0 + y 1 + y 2))
    (ho : k 10 * y 7 ≤ 0.375 * m * (y 6 + y 7))
    (hd : k 10 * (y 3 + y 5) ≤ 0.375 * m * (y 6 + y 7)) :
    Global k m E R := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  norm_num [envz_field] at h₃ h₅
  let L := y 0 + y 1 + y 2
  let w := (recycle k y + k 10) / m
  have hL : 0 < L := add_pos (add_pos (hy.1 0) (hy.1 1)) (hy.1 2)
  have hi : recycle k y * L = k 4 * y 2 := div_mul_cancel₀ _ hL.ne'
  have hw : m * w = recycle k y + k 10 := mul_div_cancel₀ _ hm.ne'
  have hf : k 4 * y 2 ≤ m * (1.375 * (y 6 + y 7) + (y 3 + y 5)) := by
    linarith only [h₃,h₅,GrowingPair.flux hy,ho]
  have hq : y 3 + y 5 ≤ 0.05 * L := by unfold L; linarith only [hu,hy.1 0]
  have hb : (y 3 + y 5) * w ≤ 0.44375 * (y 6 + y 7) + 0.05 * (y 3 + y 5) := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [hi,hf,mul_le_mul_of_nonneg_left hq (recycle_pos hk hy).le,
      congrArg (fun t => (y 3 + y 5) * t) hw,hd]
  apply occupancy_global hk hm hE (by linarith only [hr,hE]) hy ha
  · linarith only [hr,hp,hu,ht,he,hy.1 0,hy.1 3,hy.1 7,hE]
  · have h₁ : (y 3 + y 5) * w / y 4 ≤ 0.2 := by
      rw [div_le_iff₀ (hy.1 4)]
      linarith only [hb,hr,hp,hu,ht,he,hy.1 0,hy.1 3,hy.1 7,hE]
    have h₂ : (y 3 + y 5) / (y 1 + y 2) ≤ 0.05 := by
      rw [div_le_iff₀ (add_pos (hy.1 1) (hy.1 2))]
      linarith only [hu]
    linarith only [h₁,h₂]
  have hj : recycle k y * y 7 ≤ m * (0.55 * (y 6 + y 7) + 0.05 * y 7) := by
    by_cases hs : recycle k y ≤ 0.05 * m
    · linarith only [mul_le_mul_of_nonneg_right hs (hy.1 7).le,
        mul_pos hm (add_pos (hy.1 6) (hy.1 7))]
    have hl : y 7 ≤ 0.4 * L := hh
    linarith only [hi,hf,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (le_of_not_ge hs)),
      mul_le_mul_of_nonneg_left hq hm.le]
  apply lt_of_mul_lt_mul_left _ hm.le
  linarith only [hj,ho,congrArg (fun t => t * y 7) hw,mul_pos hm (hy.1 6),mul_pos hm (hy.1 7)]

end LeanTheory.CRN.Design.Critical.Driven
