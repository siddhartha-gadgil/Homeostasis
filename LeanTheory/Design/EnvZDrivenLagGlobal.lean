/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenLag

/-! # A supply test independent of nucleotide release ordering -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}

/-- Both orders and equality of ADP and ATP exit speeds are permitted. -/
theorem lag_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr' : 35 * E ≤ R) (hu : y 6 + y 7 ≤ 0.30 * R)
    (hf : 92 * cycleRate k m * E ≤ 100 * m * (y 6 + y 7)) :
    Global k m E R := by
  have ht := equilibrium_totals hm y hy.2
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun ht 0
  have hr : y 4 + y 5 + y 6 + y 7 = R := congrFun ht 1
  have hs : y 1 + y 2 + y 7 ≤ E := by linarith only [he,hy.1 0,hy.1 3,hy.1 5]
  have h₁ : 2 * R ≤ 3 * y 4 := by
    linarith only [hu,hE,hr',hr,he,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  norm_num [envz_field] at h₃ h₅
  have hi : k 10 * y 7 + m * (y 6 + y 7) ≤ cycleRate k m * (y 1 + y 2) := by
    linarith only [cycle_balance hk hm hy,GrowingPair.flux hy,h₃,h₅,
      mul_pos hm (add_pos (hy.1 3) (hy.1 5))]
  have hz : 0.92 * E ≤ y 1 + y 2 := by
    apply le_of_mul_le_mul_left _ (cycle_positive hk hm)
    linarith only [hi,hf,mul_pos (hk 10) (hy.1 7)]
  let σ := 0.08 * E / y 7
  let w := (cycleRate k m + k 10) / m
  have hσ : σ * y 7 = 0.08 * E := div_mul_cancel₀ _ (hy.1 7).ne'
  have hσ₀ : 1 ≤ σ := by
    apply le_of_mul_le_mul_right _ (hy.1 7)
    linarith only [hσ,hz,hs]
  have hw : m * w = cycleRate k m + k 10 := mul_div_cancel₀ _ hm.ne'
  have hb : w * y 7 ≤ 8 / 92 * (y 6 + y 7) := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [hf,hi,mul_le_mul_of_nonneg_left hs (cycle_positive hk hm).le,
      congrArg (fun t => t * y 7) hw]
  have hc : E * w ≤ 0.49 * y 4 * σ := by
    apply le_of_mul_le_mul_right _ (hy.1 7)
    linarith only [mul_le_mul_of_nonneg_left hb hE.le,congrArg (fun t => t * y 4) hσ,
      mul_le_mul_of_nonneg_left hu hE.le,mul_le_mul_of_nonneg_left h₁ hE.le,mul_pos hE (hy.1 4)]
  have hR : 0 < R := by linarith only [hr',hE]
  apply peak_close hk hm hE hR hy (σ := 6 * σ) (by linarith only [hσ₀])
    (Y := 100 / 92 * (y 6 + y 7))
  · intro S hS x hx
    have htr : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
    apply le_of_mul_le_mul_left _ hm
    linarith only [hf,core_load hk hm hS hx,congrArg (fun t => m * t) htr,
      mul_nonneg hm.le (hS.nonneg x hx 5),mul_nonneg hm.le (hS.nonneg x hx 7)]
  · intro S U hS h hV
    have hmin (x) (hx : x ∈ S) : 0.8 * y 4 ≤ x 4 := by
      apply le_of_mul_le_mul_left _ hm
      linarith only [core_load hk hm hS hx,hf,mul_le_mul_of_nonneg_left hu hm.le,
        congrArg (fun t => t * m) hr,mul_pos hm (hy.1 5),mul_pos hm hR]
    have hv : E * U 4 ≤ 0.49 * y 4 * σ * U 6 := by
      linarith only [mul_le_mul_of_nonneg_left hV hE.le,mul_le_mul_of_nonneg_right hc (h 6).pos]
    have h₀ := lag_stock hk hm hy hS h hmin hz (by linarith only [h₁,hr',hE]) hσ₀
      (by linarith only [hσ,hz,hE]) hv
    linarith only [h₀]
  have hp := add_pos (hy.1 6) (hy.1 7)
  linarith only [congrArg (fun t => (y 6 + y 7) * t) hσ,
    mul_le_mul_of_nonneg_left hb (add_pos (hy.1 1) (hy.1 2)).le,
    mul_le_mul_of_nonneg_right hz hp.le,mul_pos hE hp]

end LeanTheory.CRN.Design.Critical.Driven
