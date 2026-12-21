/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenLoaded

/-! # A combined sensor pool suffices -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

open Copy.Center

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}

/-- No need to distinguish free sensor from ADP-bound sensor.
The second alternative permits any nucleotide competition. -/
theorem combined (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hR : 35 * E ≤ R)
    (hl : 0.24 * R ≤ y 6 + y 7) (hu : y 6 + y 7 ≤ 0.30 * R)
    {D : ℝ} (hd : D = y 0 + y 7 + y 1)
    (hf : 32 * y 7 * (y 6 + y 7) ≤ D ^ 2)
    (ha : Sensor.ratio k ≤ 2 ∨ 96 * k 10 * y 7 ≤ m * D) :
    Global k m E R := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hz : D ≤ E := by linarith only [hd,he,hy.1 2,hy.1 3,hy.1 5]
  have hp : 8 * E ≤ y 6 + y 7 := by linarith only [hR,hl,hE]
  by_cases hh : 16 * y 7 ≤ y 0
  · rcases ha with ha|ha
    · exact Facet.catalytic hk hm hE hy hR (by linarith only [hl,hR]) hu hh (Or.inl ha)
    apply Facet.transfer hk hm hE hy hR hl hu hh
    linarith only [GrowingPair.flux hy,ha,mul_le_mul_of_nonneg_left
      (show D ≤ y 6 + y 7 by linarith only [hz,hp,hE]) hm.le,mul_pos (hk 10) (hy.1 7)]
  have hD : 0 < D := by linarith only [hd,hy.1 0,hy.1 1,hy.1 7]
  have hb : 256 * y 7 ≤ D := by
    apply le_of_mul_le_mul_right _ hD
    linarith only [hf,mul_le_mul_of_nonneg_left
      (show 8 * D ≤ y 6 + y 7 by linarith only [hz,hp]) (hy.1 7).le]
  have hw : 0.93 * D ≤ y 1 := by linarith only [hd,hb,hh,hD]
  have hs := mul_self_le_mul_self (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.93) hD.le) hw
  rcases ha with ha|ha
  · exact free_reading hk hm hE hy hR hl hu
      (by linarith only [hs,hf,sq_nonneg D]) (Or.inl ha)
  apply free_flux hk hm hE hy hR hl
  have ht : k 10 * y 7 * (y 1 + y 7) ≤ m * D ^ 2 / 96 := by
    linarith only [mul_le_mul_of_nonneg_right ha hD.le,
      mul_pos (mul_pos (hk 10) (hy.1 7)) (hy.1 0),congrArg (fun t => k 10 * y 7 * t) hd]
  linarith only [ht,mul_le_mul_of_nonneg_left hf hm.le,mul_le_mul_of_nonneg_left hs hm.le,
    mul_le_mul_of_nonneg_left hp (mul_pos hm (hy.1 7)).le,mul_pos hm (sq_pos_of_pos hD)]

end LeanTheory.CRN.Design.Critical.Driven
