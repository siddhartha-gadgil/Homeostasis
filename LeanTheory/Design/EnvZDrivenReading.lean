/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenFree
public import LeanTheory.Design.EnvZFacetTurnover

/-! # Concentration tests with no restriction on ADP occupancy -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

open Copy.Center

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}

/-- Use the production balance to bound the contribution of the two exits. -/
theorem free_supply (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) :
    (productive k + k 10) * y 1 ≤
      m * (y 6 + y 7 + E) + k 10 * (y 1 + y 7) := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have h₂ := hy.2 2
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  norm_num [envz_field] at h₂ h₃ h₅
  have hq : productive k * y 1 ≤ (k 4 + m) * y 2 := by
    unfold productive
    rw [div_mul_eq_mul_div,div_le_iff₀ (add_pos (hk 3) (hk 4))]
    linarith only [congrArg (fun z => k 4 * z) h₂,mul_pos (mul_pos hm (hy.1 2)) (hk 3)]
  linarith only [hq,h₃,h₅,GrowingPair.flux hy,mul_le_mul_of_nonneg_left
    (show y 2 + y 3 + y 5 ≤ E by linarith only [he,hy.1 0,hy.1 1,hy.1 7]) hm.le]

/-- The only kinetic quantity needed in this sufficient test is catalytic exit
relative to growth, also accessible from two equilibrium readings. -/
theorem free_flux (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hR : 35 * E ≤ R)
    (hl : 0.24 * R ≤ y 6 + y 7)
    (hf : 18 * (m * (y 6 + y 7 + E) + k 10 * (y 1 + y 7)) * y 7 ≤ m * y 1 ^ 2) :
    Global k m E R := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hz : y 1 ≤ E := by linarith only [he,hy.1 0,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  have hr : 0 < R := by linarith only [hR,hE]
  have hp : 18 * E * y 7 ≤ E * E := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [hf,mul_pos (mul_pos (hk 10) (add_pos (hy.1 1) (hy.1 7))) (hy.1 7),
      mul_pos (mul_pos hm (add_pos (hy.1 6) (hy.1 7))) (hy.1 7),
      mul_le_mul_of_nonneg_left (mul_self_le_mul_self (hy.1 1).le hz) hm.le]
  have hd : 4 * R + y 1 < 18 * y 6 := by
    have hu : 18 * y 7 ≤ E := le_of_mul_le_mul_left (by linarith only [hp] :
      E * (18 * y 7) ≤ E * E) hE
    linarith only [hu,hR,hz,hl,hE]
  let c := (productive k + k 10) / m
  have hc : m * c = productive k + k 10 := mul_div_cancel₀ _ hm.ne'
  have hb : 18 * c * y 7 ≤ y 1 := by
    apply le_of_mul_le_mul_left _ (mul_pos hm (hy.1 1))
    linarith only [hf,mul_le_mul_of_nonneg_right (free_supply hk hm hy) (hy.1 7).le,
      congrArg (fun t => t * y 1 * y 7) hc]
  apply free_global hk hm hE hr hy
  have hq : 0 < productive k := div_pos (mul_pos (hk 2) (hk 4)) (add_pos (hk 3) (hk 4))
  linarith only [mul_lt_mul_of_pos_right hd (mul_pos (div_pos (add_pos hq (hk 10)) hm) (hy.1 7)),
    mul_le_mul_of_nonneg_left hb (hy.1 6).le]


/-- A bound on free sensor in place of the conditional ADP fraction.
Fast catalytic removal only requires the competition comparison. -/
theorem free_reading (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hR : 35 * E ≤ R)
    (hl : 0.24 * R ≤ y 6 + y 7) (hu : y 6 + y 7 ≤ 0.30 * R)
    (hf : 24 * y 7 * (y 6 + y 7) ≤ y 1 ^ 2)
    (ha : Sensor.ratio k ≤ 2 ∨ k 10 ≤ m) : Global k m E R := by
  have ht := equilibrium_totals hm y hy.2
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun ht 0
  have hz : y 1 + y 7 ≤ E := by linarith only [he,hy.1 0,hy.1 2,hy.1 3,hy.1 5]
  have hr : 0 < R := by linarith only [hR,hE]
  have hP := add_pos (hy.1 6) (hy.1 7)
  by_cases ho : k 10 ≤ m
  · apply free_flux hk hm hE hy hR hl
    have h₁ : 18 * (m * (y 6 + y 7 + E) + k 10 * (y 1 + y 7)) ≤
        24 * m * (y 6 + y 7) := by
      linarith only [mul_le_mul_of_nonneg_right ho (add_pos (hy.1 1) (hy.1 7)).le,
        mul_le_mul_of_nonneg_left (show 6 * E ≤ y 6 + y 7 by linarith only [hE,hl,hR]) hm.le,
        mul_le_mul_of_nonneg_left hz hm.le]
    linarith only [mul_le_mul_of_nonneg_right h₁ (hy.1 7).le,mul_le_mul_of_nonneg_left hf hm.le]
  have ha := ha.resolve_right ho
  have ho := (lt_of_not_ge ho).le
  · apply global_of_class hm
    apply sparse_global k m E R ((y 6 + y 7) / R) (1 / 2)
      (E / (24 * (y 6 + y 7))) y hk hm.le hE hy ht hR (div_mul_cancel₀ _ hr.ne').symm
      ((le_div_iff₀ hr).mpr hl) ((div_le_iff₀ hr).mpr (by linarith only [hu])) (Or.inl rfl)
    · rw [div_le_div_iff₀ (add_pos (add_pos (hy.1 0) (hy.1 7)) (hy.1 1))
        (mul_pos (by norm_num) hP)]
      linarith only [hf,mul_le_mul_of_nonneg_right hz (hy.1 1).le,
        mul_pos hE (add_pos (hy.1 0) (hy.1 7)),mul_pos (hy.1 7) (hy.1 1)]
    · rw [div_le_iff₀ (mul_pos (by norm_num) hP)]
      linarith only [hE,hR,hl]
    · linarith only [ha]
    apply le_trans _ (show 0.4 * k 10 * E ≤ _ from
      le_of_sub_nonneg (by
        have ht' := div_pos hE (mul_pos (show (0:ℝ) < 24 by norm_num) hP)
        linarith only [mul_pos (mul_pos ht' (hk 9)) hE,mul_pos (hk 9) hE]))
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div,
      div_le_iff₀ (mul_pos (by norm_num) hP)]
    linarith only [mul_le_mul_of_nonneg_right ho (mul_pos hE hP).le,
      mul_le_mul_of_nonneg_left (show y 6 + E ≤ 2 * (y 6 + y 7) by
        linarith only [hl,hR,hE,hy.1 7]) (mul_pos hm hE).le,mul_pos (mul_pos hm hE) hP]


end LeanTheory.CRN.Design.Critical.Driven
