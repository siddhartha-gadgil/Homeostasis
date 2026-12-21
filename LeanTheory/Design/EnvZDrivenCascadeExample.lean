/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenDonorFamily

/-! # Convergence at five percent relative donor occupancy -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

/-- In the stimulated output band, two comparisons among sensor
concentrations suffice in addition to the abundance and output ranges. -/
theorem stimulated_cascade {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hr : 35 * E ≤ R)
    (hl : 0.24 * R ≤ y 6 + y 7) (hp : y 6 + y 7 ≤ 0.30 * R)
    (hs : 20 * (y 3 + y 5) ≤ y 1 + y 2)
    (ha : 34 * (y 7 + 2 * (y 3 + y 5)) ≤ y 0) :
    Global k m E R := by
  apply cascade_global hk hm hE hy hr hp hs
  have hR : 0 < R := by linarith only [hr,hE]
  linarith only [mul_le_mul_of_nonneg_left hl (hy.1 0).le,
    mul_le_mul_of_nonneg_right ha hR.le,mul_pos hR (hy.1 0)]


def cascadeState : State :=
  ![0.938,0.02,0.02,0.001,25.549,0.001,9.43,0.02]

def cascadeRates : Fin 11 → ℝ :=
  ![1,94.8,1474.6,1,1472.6,29.452/(0.001*25.549),1,29450,20.04/(0.938*9.43),1,1000]

/-- Both previous sensor tests against the free plus ATP-bound pool fail. -/
theorem cascade_example :
    let x := cascadeState
    let k := cascadeRates
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 x ∧ Global k 1 1 35 ∧
      x 6 + x 7 = 0.27 * 35 ∧ k 10 * x 7 = 20 ∧
      x 1 + x 2 = 20 * (x 3 + x 5) ∧ x 1 + x 2 < 120 * (x 3 + x 5) ∧
      x 1 + x 2 < 60 * (x 7 + 2 * (x 3 + x 5)) := by
  intro x k
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> norm_num [k,cascadeRates]
  have hx : Growth.PositiveSteady k 1 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> norm_num [x,cascadeState]
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> norm_num [x,cascadeState,k,cascadeRates]
  have hg : Global k 1 1 35 := by
    apply stimulated_cascade hk zero_lt_one zero_lt_one hx
    all_goals norm_num [x,cascadeState]
  refine ⟨hk,hx,hg,?_,?_,?_,?_,?_⟩
  all_goals norm_num [x,cascadeState,k,cascadeRates]

end LeanTheory.CRN.Design.Critical.Driven
