/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenBrake

/-! # A removal flux test relative to free unphosphorylated regulator -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}

/-- The catalytic flux is compared with dilution of free OmpR.
There is no lower bound on the fraction phosphorylated. -/
theorem brake_pools (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (ha : k 0 ≤ k 3 + k 4)
    (hr : 3 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (hu : 3 * (y 3 + y 5) ≤ y 7) (hh : 20 * y 7 ≤ y 1 + y 2)
    (hx : 8 * R * y 7 ≤ y 0 * (y 6 + y 7))
    (ho : k 10 * y 7 ≤ 0.45 * m * y 4) :
    Global k m E R := by
  have hR : 0 < R := by linarith only [hr,hE]
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  have h₇ := hy.2 7
  norm_num [envz_field] at h₃ h₅ h₇
  have hf : k 4 * y 2 = m * (y 6 + y 7 + (y 3 + y 5)) + k 10 * y 7 := by
    linarith only [h₃,h₅,GrowingPair.flux hy]
  have hyh : 24 * y 7 ≤ y 6 + y 7 := by
    apply le_of_mul_le_mul_left _ hR
    have hi : 3 * y 0 ≤ R := by
      linarith only [he,hr,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
    linarith only [hx,mul_le_mul_of_nonneg_right hi (add_pos (hy.1 6) (hy.1 7)).le]
  have hmin : y 6 + y 7 + (y 3 + y 5) ≤ 0.5 * y 4 := by
    linarith only [ht,hp,hu,hh,hr,he,hE,hy.1 0,hy.1 3,hy.1 5]
  let w := (recycle k y + k 10) / m
  have hw : w * y 7 ≤ 0.5 * y 4 := by
    have hi : recycle k y * (y 0 + y 1 + y 2) = k 4 * y 2 :=
      div_mul_cancel₀ _ (add_pos (add_pos (hy.1 0) (hy.1 1)) (hy.1 2)).ne'
    apply le_of_mul_le_mul_left _ hm
    rw [← mul_assoc,show m * w = recycle k y + k 10 from mul_div_cancel₀ _ hm.ne']
    linarith only [hi,hf,ho,mul_le_mul_of_nonneg_left hmin hm.le,
      mul_le_mul_of_nonneg_left hh (recycle_pos hk hy).le,
      mul_pos (recycle_pos hk hy) (hy.1 0),mul_pos hm (hy.1 4)]
  let β := k 10 / (k 9 + k 10)
  have hK := add_pos (hk 9) (hk 10)
  have hb : 0 < β := div_pos (hk 10) hK
  have hb' : β ≤ 1 := (div_le_one hK).mpr (by linarith only [hk 9])
  have hβ : β * (k 9 + k 10) = k 10 := div_mul_cancel₀ _ hK.ne'
  refine brake_global hk hm hE hR hy ha ?_ ?_ hw hb hb' hβ ?_
  · linarith only [ht,hmin,hy.1 3]
  · have h₁ : (y 3 + y 5) / (y 1 + y 2) ≤ 1 / 60 := by
      rw [div_le_iff₀ (add_pos (hy.1 1) (hy.1 2))]
      linarith only [hu,hh]
    have h₂ : (y 3 + y 5) * w / y 4 ≤ 1 / 6 := by
      rw [div_le_iff₀ (hy.1 4)]
      have hw' : 0 < w := div_pos (add_pos (recycle_pos hk hy) (hk 10)) hm
      linarith only [hw,mul_le_mul_of_nonneg_right hu hw'.le]
    linarith only [h₁,h₂]
  have hb₀ := mul_pos (mul_pos hb (hk 8)) (hy.1 0)
  have hl : k 10 * y 7 ≤ β * k 8 * y 0 * y 6 := by
    linarith only [congrArg (fun t => β * t) h₇,congrArg (fun t => t * y 7) hβ,
      mul_pos (mul_pos hb hm) (hy.1 7)]
  linarith only [hl,hf,cycle_balance hk hm hy,mul_le_mul_of_nonneg_left hu hm.le,
    mul_le_mul_of_nonneg_left hh (cycle_positive hk hm).le,
    mul_le_mul_of_nonneg_left hx (mul_pos hb (hk 8)).le,
    mul_le_mul_of_nonneg_left hyh hm.le,mul_le_mul_of_nonneg_left hyh hb₀.le,
    mul_pos hm (hy.1 7),mul_pos hb₀ (hy.1 7)]

end LeanTheory.CRN.Design.Critical.Driven
