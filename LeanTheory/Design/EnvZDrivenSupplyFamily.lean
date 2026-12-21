/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenSupply

/-! # A free sensor family with unbounded donor to ADP ratio -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

/-- Fix the output and donor amounts while ADP occupancy falls. -/
def supplyState (u : ℝ) : State :=
  ![u,0.99,0.004-1.01*u,0.003,25.547,0.003,9.45-0.01*u,0.01*u]

/-- The catalytic flux is twenty at every member of this family. -/
def supplyRates (u : ℝ) : Fin 11 → ℝ :=
  let t := 0.004-1.01*u
  let f := 29.456/t
  ![1,2.01*u/0.99,(f+2)*t/0.99,1,f,29.456/(0.003*25.547),1,29.45/0.003,
    (20+0.02*u)/(u*(9.45-0.01*u)),1,2000/u]

/-- The large competition ratio coexists with substantial removal flux. -/
theorem supply_family {u : ℝ} (hu : 0 < u) (hu' : u ≤ 0.001) :
    let x := supplyState u
    let k := supplyRates u
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 x ∧ Global k 1 1 35 ∧
      loadRatio k 1 * (2.01*u) = 29.456 ∧ x 6 + x 7 = 0.27 * 35 ∧
      k 10 * x 7 = 20 ∧ x 0 * (x 6 + x 7) < 8 * 35 * (x 7 + 2 * (x 3 + x 5)) := by
  intro x k
  have ht : 0 < 0.004-1.01*u := by linarith only [hu']
  have hy : 0 < 9.45-0.01*u := by linarith only [hu']
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> dsimp [k,supplyRates] <;> positivity
  have hx : Growth.PositiveSteady k 1 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> dsimp [x,supplyState] <;> positivity
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> dsimp [x,supplyState,k,supplyRates] <;>
      field_simp (disch := first | positivity | linarith only [hu,hu']) <;> ring
  have hg : Global k 1 1 35 := by
    apply supply_global hk zero_lt_one zero_lt_one hx
    all_goals norm_num [x,supplyState]
    linarith only [hu]
  refine ⟨hk,hx,hg,?_,?_,?_,?_⟩
  · unfold loadRatio
    rw [div_mul_eq_mul_div,div_eq_iff (mul_pos (hk 1)
      (add_pos (add_pos (hk 3) (hk 4)) zero_lt_one)).ne']
    dsimp [k,supplyRates]
    field_simp
    ring
  · norm_num [x,supplyState]
  · dsimp [k,x,supplyRates,supplyState]
    field_simp
    ring
  · dsimp [x,supplyState]
    linarith only [hu,hu']

/-- No fixed upper bound on donor relative to ADP is needed. -/
theorem supply_unbounded (B : ℝ) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 0.001 ∧
      Growth.PositiveSteady (supplyRates u) 1 1 35 (supplyState u) ∧
      Global (supplyRates u) 1 1 35 ∧ B * supplyState u 0 < supplyState u 3 + supplyState u 5 ∧
      B < loadRatio (supplyRates u) 1 := by
  let u := 0.001 / (1 + |B|)
  have hu : 0 < u := by unfold u; positivity
  have he : u * (1 + |B|) = 0.001 := div_mul_cancel₀ _ (by positivity)
  have hu' : u ≤ 0.001 := by linarith only [he,mul_nonneg hu.le (abs_nonneg B)]
  obtain ⟨_,hx,hg,hk,_⟩ := supply_family hu hu'
  refine ⟨u,hu,hu',hx,hg,?_,?_⟩
  · dsimp [supplyState]
    linarith only [he,hu,mul_le_mul_of_nonneg_left (le_abs_self B) hu.le]
  apply lt_of_mul_lt_mul_right _ hu.le
  linarith only [he,hu,hk,mul_le_mul_of_nonneg_left (le_abs_self B) hu.le]

end LeanTheory.CRN.Design.Critical.Driven
