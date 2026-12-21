/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZFacetPools

/-! # Unbounded reversible dissociation at fixed occupancy -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy.Center.Facet

open Phase Sensor Set Real Energy


def state : State := ![0.2,0.25,0.1,0.3375,25.45,0.1,9.4375,0.0125]

def rates (N : ℝ) : Fin 11 → ℝ :=
  ![11.4375,10,41.1,1,100.75,9.8375/(0.3375*25.45),1,96.375,(N+16)/151,N,15]

/-- The complex fraction among ADP-loaded sensors is exactly one in seventeen.
Only dissociation and the compensating association constant vary. -/
theorem family {N : ℝ} (hn : 0 < N) :
    let k := rates N
    let x := state
    Growth.PositiveSteady k 1 1 35 x ∧ Global k 1 1 35 ∧
    x 6 + x 7 = 0.27 * 35 ∧ 16 * x 7 = x 0 ∧ k 10 = 15 ∧ k 9 = N ∧
    4 < ratio k ∧ 1 < (x 0 + x 7) / (x 0 + x 7 + x 1) * ratio k ∧
    5 < k 0 * ratio k := by
  intro k x
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> norm_num [k,rates] <;> linarith
  have hx : Growth.PositiveSteady k 1 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> norm_num [x,state]
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> norm_num [x,state,k,rates] <;> ring
  refine ⟨hx,?_,?_⟩
  · apply catalytic hk zero_lt_one one_pos hx
    all_goals norm_num [x,state,k,rates]
  norm_num [x,state,k,rates,ratio]

end LeanTheory.CRN.Design.Critical.Copy.Center.Facet
