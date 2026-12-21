/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenTwinFamily

/-! # Arbitrarily small free plus ATP-bound pool relative to removal complex -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

/-- In the stimulated output band, two comparisons among sensor
concentrations suffice in addition to the abundance and output ranges. -/
theorem stimulated_donor {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hr : 35 * E ≤ R)
    (hl : 0.24 * R ≤ y 6 + y 7) (hp : y 6 + y 7 ≤ 0.30 * R)
    (hs : 120 * (y 3 + y 5) ≤ y 1 + y 2)
    (ha : 34 * (y 7 + 2 * (y 3 + y 5)) ≤ y 0) :
    Global k m E R := by
  apply donor_global hk hm hE hy hr hp hs
  have hR : 0 < R := by linarith only [hr,hE]
  linarith only [mul_le_mul_of_nonneg_left hl (hy.1 0).le,
    mul_le_mul_of_nonneg_right ha hR.le,mul_pos hR (hy.1 0)]


def donorState (u : ℝ) : State :=
  ![0.98-242*u,120*u,120*u,u,25.55-u,u,9.43,0.02]

def donorRates (u : ℝ) : Fin 11 → ℝ :=
  let f := (29.45+2*u)/(120*u)
  ![1,(2*(0.98-242*u)+0.02)/(120*u),f+2,1,f,
    (29.45+2*u)/(u*(25.55-u)),1,29.45/u,20.04/((0.98-242*u)*9.43),1,1000]

/-- A family at fixed positive dilution and fixed catalytic throughput. -/
theorem donor_family {u : ℝ} (hu : 0 < u) (hu' : u ≤ 0.0001) :
    let k := donorRates u
    let x := donorState u
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 x ∧ Global k 1 1 35 ∧
      x 6 + x 7 = 0.27 * 35 ∧ k 10 * x 7 = 20 ∧
      x 1 + x 2 = 120 * (x 3 + x 5) ∧
      x 1 + x 2 < 60 * (x 7 + 2 * (x 3 + x 5)) := by
  intro k x
  have ha : 0 < 0.98 - 242*u := by linarith only [hu']
  have hr : 0 < 25.55 - u := by linarith only [hu']
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> dsimp [k,donorRates] <;> positivity
  have hx : Growth.PositiveSteady k 1 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> dsimp [x,donorState] <;> positivity
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> dsimp [x,donorState,k,donorRates] <;> field_simp <;> ring_nf
    have hp : 0 < 49 / (50:ℝ) - u * 242 := by linarith only [hu']
    field_simp
    ring_nf
    have hq : 0 < 49 - u * 12100 := by linarith only [hp]
    field_simp
    ring
  have hg : Global k 1 1 35 := by
    apply stimulated_donor hk zero_lt_one zero_lt_one hx
    all_goals norm_num [x,donorState]
    all_goals linarith only [hu,hu']
  refine ⟨hk,hx,hg,?_,?_,?_,?_⟩
  all_goals norm_num [x,donorState,k,donorRates]
  all_goals linarith only [hu,hu']

/-- No finite upper bound for the removal-to-nucleotide concentration ratio. -/
theorem donor_unbounded (B : ℝ) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 0.0001 ∧
      Growth.PositiveSteady (donorRates u) 1 1 35 (donorState u) ∧
      Global (donorRates u) 1 1 35 ∧
      B * (donorState u 1 + donorState u 2) < donorState u 7 := by
  let u := 0.00005 / (1 + |B|)
  have hu : 0 < u := by unfold u; positivity
  have he : u * (1 + |B|) = 0.00005 := div_mul_cancel₀ _ (by positivity)
  have hu' : u ≤ 0.0001 := by linarith only [he,mul_nonneg hu.le (abs_nonneg B)]
  obtain ⟨_,hx,hg,_⟩ := donor_family hu hu'
  refine ⟨u,hu,hu',hx,hg,?_⟩
  dsimp [donorState]
  linarith only [he,hu,mul_le_mul_of_nonneg_left (le_abs_self B) hu.le]

end LeanTheory.CRN.Design.Critical.Driven
