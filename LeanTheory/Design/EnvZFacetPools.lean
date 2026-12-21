/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZFacetCatalysis

/-! # Stability with either limited competition or limited catalytic removal -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy.Center.Facet

open Phase Sensor Set Real Energy


open Damping

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}

/-- All chemical exits are allowed under an occupancy and competition comparison.
The lower pool threshold is absolute. -/
theorem scarce (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hR : 35 * E ≤ R)
    (hl : 8.4 * E ≤ y 6 + y 7) (hu : y 6 + y 7 ≤ 0.30 * R)
    (hh : 16 * y 7 ≤ y 0) {γ : ℝ}
    (hg : γ = 1 / 2 ∨ (y 0 + y 7) / (y 0 + y 7 + y 1) ≤ γ)
    (ha : γ * ratio k * E ≤ min (R / 35) (5 * (y 6 + y 7) / 42)) :
    Global k m E R := by
  rcases le_total (k 9 + k 10) (3.4 * m) with hK|hK
  · exact thirty hk hm hE hy (by linarith) (by linarith) hu hh hK
  have hr : 0 < R := by linarith only [hE,hR]
  let W := min (R / 35) (5 * (y 6 + y 7) / 42)
  have he : E ≤ W := le_min (by linarith) (by linarith)
  have h₁ : W ≤ R / 35 := min_le_left _ _
  have h₂ : W ≤ 5 * (y 6 + y 7) / 42 := min_le_right _ _
  have h₃ : y 6 + E ≤ 11.5 * W := by
    unfold W at *
    rcases le_total (R / 35) (5 * (y 6 + y 7) / 42) with h|h
    · rw [min_eq_left h]; linarith only [hR,hu,hy.1 7]
    rw [min_eq_right h]; linarith only [hl,hE,hy.1 7]
  have hf : y 6 + y 7 = (y 6 + y 7) / R * R := (div_mul_cancel₀ _ hr.ne').symm
  apply global_of_class hm
  apply absolute_sparse k m E R _ γ (1 / 17) y hk hm.le hE hy (equilibrium_totals hm y hy.2)
    he (by linarith only [h₁]) hf (by linarith only [h₂,hf])
    ((div_le_iff₀ hr).mpr (by linarith only [hu])) hg ?_ (by norm_num) ha ?_
  · rw [div_le_iff₀ (add_pos (add_pos (hy.1 0) (hy.1 7)) (hy.1 1))]
    linarith only [hh,hy.1 1]
  have hp := hE.trans_le he
  linarith only [mul_le_mul_of_nonneg_left h₃ hm.le,mul_pos (hk 9) hE,
    mul_le_mul_of_nonneg_right hK hp.le,mul_pos hm hp]

/-- No restriction on reversible dissociation. -/
theorem catalytic (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hR : 35 * E ≤ R)
    (hl : 8.4 * E ≤ y 6 + y 7) (hu : y 6 + y 7 ≤ 0.30 * R)
    (hh : 16 * y 7 ≤ y 0) (hc : ratio k ≤ 2 ∨ k 10 ≤ 15 * m) :
    Global k m E R := by
  by_cases ha : ratio k ≤ 2
  · apply scarce hk hm hE hy hR hl hu hh (γ := 1 / 2) (Or.inl rfl)
    apply le_min <;> linarith only [hR,hl,mul_le_mul_of_nonneg_right ha hE.le]
  have ho := hc.resolve_left ha
  rcases le_total (k 9 + k 10) (3.4 * m) with hK|hK
  · exact thirty hk hm hE hy (by linarith) (by linarith) hu hh hK
  have ht := equilibrium_totals hm y hy.2
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun ht 0
  have hr : y 4 + y 5 + y 6 + y 7 = R := congrFun ht 1
  have hp : 8 * E ≤ y 6 := by linarith only [hh,he,hl,hE,hy.1 1,hy.1 2,hy.1 3,hy.1 5]
  have hv : 2 * R ≤ 3 * y 4 := by
    linarith only [hr,he,hR,hu,hE,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]
  have h₀ : 0 < R := by linarith only [hR,hE]
  rcases le_total (k 0 * ratio k) (5 * m) with hs|hs
  · exact limited hk hm hE h₀ hy hh ho hp hs
  exact rapid hk hm hE h₀ hy hv hh ho hp (by linarith only [hK,hm]) (le_of_not_ge ha) hs

end LeanTheory.CRN.Design.Critical.Copy.Center.Facet
