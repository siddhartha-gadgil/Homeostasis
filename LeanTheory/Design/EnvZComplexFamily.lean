/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZComplexGlobal

/-! # Independent limits of slow ADP capture and slow removal chemistry -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Damping

open Phase Sensor Filters

def slowChem (B u : ℝ) : Fin 11 → ℝ :=
  ![120,B,116,1,376/15,160/11,1,14,u/100,u,u]

/-- The phosphorylation range follows from the balances in this family. -/
theorem slow_range (B u : ℝ) (hB : B ≤ 6) (hu : 0 < u) (hu₁ : u ≤ 1) (x : State)
    (hx : Growth.PositiveSteady (slowChem B u) 1 1 35 x) :
    7 ≤ x 6 + x 7 ∧ x 6 + x 7 ≤ 8.1 := by
  have tx := equilibrium_totals zero_lt_one x hx.2
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = 1 := congrFun tx 0
  have ht : x 4 + x 5 + x 6 + x 7 = 35 := congrFun tx 1
  have h₀ := hx.2 0
  have h₂ := hx.2 2
  have h₃ := hx.2 3
  have h₅ := hx.2 5
  have h₆ := hx.2 6
  have h₇ := hx.2 7
  norm_num [envz_field,slowChem] at h₀ h₂ h₃ h₅ h₆ h₇
  have hf : 14 * x 5 = x 6 + x 7 + u*x 7 := by linarith only [h₆,h₇]
  have hp : 376/15 * x 2 = 15*x 5 + x 3 := by linarith only [h₃,h₅]
  constructor
  · by_contra! h
    have hr : 27 ≤ x 4 := by linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 7]
    have hh : x 7 ≤ x 0 := by
      linarith only [h₇,mul_le_mul_of_nonneg_left
        (show u * x 6 ≤ 7 by linarith [hx.1 7,mul_le_mul_of_nonneg_right hu₁ (hx.1 6).le])
        (hx.1 0).le,mul_pos hu (hx.1 7),hx.1 0]
    have ha : 121*x 0 + x 7 ≤ 6*x 1 := by
      linarith only [h₀,h₇,mul_le_mul_of_nonneg_right hB (hx.1 1).le]
    linarith only [he,h₂,h₅,hf,hp,h,hh,ha,mul_le_mul_of_nonneg_right hu₁ (hx.1 7).le,
      hx.1 0,hx.1 7,mul_le_mul_of_nonneg_left hr (hx.1 3).le]
  · linarith only [he,h₂,hf,hp,hx.1 0,hx.1 3,hx.1 7,mul_pos hu (hx.1 7)]

/-- The two speeds may independently approach zero. -/
theorem slow_family (B u : ℝ) (hb : 0 < B) (hB : B ≤ 6) (hu : 0 < u) (hu₁ : u ≤ 1) :
    Cut.ClassGlobal (slowChem B u) 1 1 35 ∧
      100 ≤ B * Sensor.ratio (slowChem B u) ∧
      8 ≤ ceiling (slowChem B u 2) (slowChem B u 3) (slowChem B u 4) (slowChem B u 7) := by
  have hk : ∀ i, 0 < slowChem B u i := by
    intro i
    fin_cases i <;> norm_num [slowChem] <;> positivity
  obtain ⟨x,hx⟩ := Growth.equilibrium_exists hk zero_lt_one zero_lt_one (by norm_num : (0:ℝ)<35)
  have tx := equilibrium_totals zero_lt_one x hx.2
  obtain ⟨hl,hh⟩ := slow_range B u hB hu hu₁ x hx
  let f := (x 6 + x 7) / 35
  have hf : x 6 + x 7 = f * 35 := by unfold f; ring
  have hf' : f * 35 ≤ 8.1 := by linarith
  have hf₀ : 0 < f := by linarith
  refine ⟨?_,?_,by norm_num [ceiling,slowChem]⟩
  · apply weak_capture _ 1 1 35 f x hk zero_le_one one_pos hx tx (by norm_num) hf
      (by linarith) (by linarith)
    · right
      norm_num [adpFraction,Sensor.ratio,slowChem]
      field_simp
      linarith only [hu,mul_pos hu hb,mul_pos hu hf₀,hb,
        mul_le_mul_of_nonneg_left hf' hu.le,mul_pos hb (mul_pos hu hf₀)]
    · norm_num [ceiling,slowChem]
      linarith only [hu,sq_nonneg u,mul_le_mul_of_nonneg_left hf' hu.le,
        mul_nonneg (sq_nonneg u) hf₀.le]
  · norm_num [Sensor.ratio,slowChem]
    field_simp
    norm_num


/-- The earlier common weight cannot satisfy its cycle-time comparison
when removal is slow enough relative to ADP capture. -/
theorem slow_separate (B u : ℝ) (hb : 0 < B) (hB : B ≤ 6) (hu : 0 < u)
    (hs : 100 * u ≤ B) (x : State) (hx : Growth.PositiveSteady (slowChem B u) 1 1 35 x) :
    let k := slowChem B u
    let γ := min (1 / 2) ((x 0 + x 7) / (x 0 + x 7 + x 1))
    k 9 + k 10 + γ * k 9 < γ * ceiling (k 2) (k 3) (k 4) (k 7) := by
  have h₀ := hx.2 0
  have h₇ := hx.2 7
  norm_num [envz_field,slowChem] at h₀ h₇
  let γ := min (1 / 2) ((x 0 + x 7) / (x 0 + x 7 + x 1))
  have hg : B / 127 ≤ γ := by
    apply le_min (by linarith)
    apply (le_div_iff₀ (add_pos (add_pos (hx.1 0) (hx.1 7)) (hx.1 1))).mpr
    linarith only [h₀,h₇,hx.1 7,mul_le_mul_of_nonneg_right hB (add_pos (hx.1 0) (hx.1 7)).le]
  have hd := (slow_family B u hb hB hu (by linarith)).2.2
  have hg' : γ ≤ 1 / 2 := min_le_left _ _
  change u + u + γ * u < γ * ceiling _ _ _ _
  linarith only [mul_le_mul_of_nonneg_left hd ((by positivity : 0 ≤ B / 127).trans hg),
    hg,hs,hu,mul_le_mul_of_nonneg_right hg' hu.le]

end LeanTheory.CRN.Design.Critical.Damping
