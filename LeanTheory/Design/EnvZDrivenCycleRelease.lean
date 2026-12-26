/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenCatalyticGlobal

/-! # Unbounded catalysis at fixed cycle throughput -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set


/-- Steady concentrations at fixed free plus ATP-bound sensor. -/
def cycleExitState (u : ℝ) : State :=
  ![0.05,0.6-u,u,0.1485,25.35,0.2,9.4485,0.0015]

/-- The productive exit varies inversely with ATP occupancy. -/
def cycleExitRates (u : ℝ) : Fin 11 → ℝ :=
  ![100,5.0515/(0.6-u),(31+2*u)/(0.6-u),1,31/u,31.0515/(0.1485*25.35),
    1,30.6515/0.2,21.2045/(0.05*9.4485),1,21.2015/0.0015]

/-- The effective rate test holds even as productive exit diverges. -/
theorem cycle_exit_family {u : ℝ} (hu : 0 < u) (hu' : u ≤ 0.1) :
    let x := cycleExitState u
    let k := cycleExitRates u
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 x ∧ Global k 1 1 35 ∧
      0.6 * cycleRate k 1 = 31 ∧ k 0 = 100 ∧ k 4 * u = 31 ∧
      x 3 + x 5 = 0.3485 ∧ x 6 + x 7 = 0.27 * 35 ∧ k 10 * x 7 > 20 := by
  intro x k
  have hz : 0 < 0.6-u := by linarith only [hu']
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> dsimp [k,cycleExitRates] <;> positivity
  have hx : Growth.PositiveSteady k 1 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> dsimp [x,cycleExitState] <;> positivity
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> dsimp [x,cycleExitState,k,cycleExitRates] <;>
      field_simp (disch := first | positivity | linarith only [hu,hu']) <;> ring
  have hf : k 4 * u = 31 := div_mul_cancel₀ _ hu.ne'
  have hc : 0.6 * cycleRate k 1 = 31 := by
    have he := cycle_balance hk zero_lt_one hx
    rw [show x 1 + x 2 = 0.6 by dsimp [x,cycleExitState]; ring,
      show x 2 = u by rfl,hf] at he
    exact (mul_comm _ _).trans he
  have hg : Global k 1 1 35 := by
    apply cycle_release_test hk zero_lt_one zero_lt_one hx
    case ha =>
      right
      rw [show k 0 = 100 by rfl]
      linarith only [hc]
    all_goals norm_num [x,cycleExitState,k,cycleExitRates]
  refine ⟨hk,hx,hg,hc,rfl,hf,?_⟩
  norm_num [x,k,cycleExitState,cycleExitRates]

/-- No finite upper bound on the ratio of productive exit to ADP release. -/
theorem cycle_exit_unbounded (B : ℝ) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 0.1 ∧ Global (cycleExitRates u) 1 1 35 ∧
      B * cycleExitRates u 0 < cycleExitRates u 4 := by
  let u := 0.1/(1+|B|)
  have hu : 0 < u := by unfold u; positivity
  have he : u * (1+|B|) = 0.1 := div_mul_cancel₀ _ (by positivity)
  have hu' : u ≤ 0.1 := by linarith only [he,mul_nonneg hu.le (abs_nonneg B)]
  obtain ⟨_,_,hg,_,ha,hf,_⟩ := cycle_exit_family hu hu'
  refine ⟨u,hu,hu',hg,?_⟩
  rw [ha]
  apply lt_of_mul_lt_mul_right _ hu.le
  linarith only [hf,he,hu,mul_le_mul_of_nonneg_left (le_abs_self B) hu.le]

end LeanTheory.CRN.Design.Critical.Driven
