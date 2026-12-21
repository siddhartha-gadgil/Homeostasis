/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenReserveFamily

/-! # Supply close to replacement of dilution loss -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}

/-- Scale the complex peak relative to the steady concentration in that
complex. Only the flux through it enters the effective comparison. -/
theorem reserve_flux (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hr' : 35 * E ≤ R)
    (hl : 0.24 * R ≤ y 6 + y 7) (hu : y 6 + y 7 ≤ 0.30 * R)
    (hz : 0.95 * E ≤ y 1)
    (hf : (productive k + k 10) * y 7 ≤ 0.075 * m * (y 6 + y 7)) :
    Global k m E R := by
  have ht := equilibrium_totals hm y hy.2
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun ht 0
  have hr : y 4 + y 5 + y 6 + y 7 = R := congrFun ht 1
  have hs : y 1 + y 7 ≤ E := by linarith only [he,hy.1 0,hy.1 2,hy.1 3,hy.1 5]
  have h₁ : 2 * R ≤ 3 * y 4 := by
    linarith only [hu,hE,hr',hr,he,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]
  let σ := E / (20 * y 7)
  let w := (productive k + k 10) / m
  have hσ : σ * (20 * y 7) = E := div_mul_cancel₀ _ (mul_pos (by norm_num) (hy.1 7)).ne'
  have hw : m * w = productive k + k 10 := mul_div_cancel₀ _ hm.ne'
  have hb : w * y 7 ≤ 0.075 * (y 6 + y 7) := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [hf,congrArg (fun t => t * y 7) hw]
  have hR : 0 < R := by linarith only [hr',hE]
  apply scaled_return hk hm hE hR hy hz (by linarith only [h₁,hr',hE]) (σ := σ)
  · apply le_of_mul_le_mul_right _ (hy.1 7)
    linarith only [hσ,hz,hs]
  · linarith only [hσ,hz,hE]
  · apply le_of_mul_le_mul_right _ (hy.1 7)
    linarith only [mul_le_mul_of_nonneg_left hb hE.le,congrArg (fun t => t * y 4) hσ,
      mul_le_mul_of_nonneg_left hu hE.le,mul_le_mul_of_nonneg_left h₁ hE.le]
  have hd : 0.175 * R < 0.95 * (y 6 - 0.075 * (y 6 + y 7)) := by
    linarith only [hl,hs,hz,hR,hr']
  linarith only [mul_lt_mul_of_pos_right hd hE,congrArg (fun t => R * t) hσ,
    mul_le_mul_of_nonneg_left hb (hy.1 1).le,
    mul_le_mul_of_nonneg_right hz (show 0 ≤ y 6 - 0.075 * (y 6 + y 7) by
      linarith only [hd,hR])]


/-- Fraction of sensor free compared with the fraction of phosphorylation
throughput needed to offset dilution. -/
theorem replacement (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hr' : 35 * E ≤ R)
    (hl : 0.24 * R ≤ y 6 + y 7) (hu : y 6 + y 7 ≤ 0.30 * R)
    (hf : 19 * E * (k 7 * y 5) ≤ 20 * m * (y 6 + y 7) * y 1) :
    Global k m E R := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hs : y 1 + y 7 ≤ E := by linarith only [he,hy.1 0,hy.1 2,hy.1 3,hy.1 5]
  have hp := mul_pos hm (add_pos (hy.1 6) (hy.1 7))
  have hc := congrArg (fun t => E * t) (GrowingPair.flux hy)
  have hz : 0.95 * E ≤ y 1 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hc,hf,mul_pos (mul_pos hE (hk 10)) (hy.1 7)]
  apply reserve_flux hk hm hE hy hr' hl hu hz
  have hb : 19 * y 7 ≤ y 1 := by linarith only [hz,hs]
  have hd : 152 * E * y 7 ≤ (y 6 + y 7) * y 1 := by
    linarith only [mul_le_mul_of_nonneg_left hb hE.le,mul_le_mul_of_nonneg_right
      (show 8 * E ≤ y 6 + y 7 by linarith only [hl,hr',hE]) (hy.1 1).le]
  apply le_of_mul_le_mul_right _ (hy.1 1)
  linarith only [mul_le_mul_of_nonneg_right (free_supply hk hm hy) (hy.1 7).le,
    hf,hc,mul_le_mul_of_nonneg_right hs (mul_pos (hk 10) (hy.1 7)).le,
    mul_le_mul_of_nonneg_left hs hp.le,mul_le_mul_of_nonneg_left hd hm.le,
    mul_pos hp (hy.1 1)]

/-- Effective phosphate supply per free EnvZ at the prescribed dilution. -/
def inputRate (k : Fin 11 → ℝ) (m : ℝ) := k 2 * k 4 / (k 3 + k 4 + m)

/-- No steady sensor state needs to be measured. -/
theorem capacity_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hr' : 35 * E ≤ R)
    (hl : 0.24 * R ≤ y 6 + y 7) (hu : y 6 + y 7 ≤ 0.30 * R)
    (hf : 19 * inputRate k m * E ≤ 20 * m * (y 6 + y 7)) :
    Global k m E R := by
  have h₂ := hy.2 2
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  norm_num [envz_field] at h₂ h₃ h₅
  have hi : inputRate k m * y 1 = k 4 * y 2 := by
    unfold inputRate
    rw [div_mul_eq_mul_div,div_eq_iff (add_pos (add_pos (hk 3) (hk 4)) hm).ne']
    linarith only [congrArg (fun t => k 4 * t) h₂]
  apply replacement hk hm hE hy hr' hl hu
  have hj : k 7 * y 5 ≤ inputRate k m * y 1 := by
    linarith only [hi,h₃,h₅,mul_pos hm (add_pos (hy.1 3) (hy.1 5))]
  linarith only [mul_le_mul_of_nonneg_right hf (hy.1 1).le,mul_le_mul_of_nonneg_left hj hE.le]



end LeanTheory.CRN.Design.Critical.Driven
