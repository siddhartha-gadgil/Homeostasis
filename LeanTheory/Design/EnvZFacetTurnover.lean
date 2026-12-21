/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZFacetFlux

/-! # Unbounded catalytic rate at fixed removal flux -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy.Center.Facet

open Phase Sensor Set Real Energy

def fluxState (h : ℝ) : State := ![0.203-h,0.25,0.1,0.347,25.45,0.1,9.45-h,h]

def fluxRates (h : ℝ) : Fin 11 → ℝ :=
  ![2.297/(0.203-h),10,41.588,1,101.97,9.95/(0.347*25.45),1,97.5,
    (0.3+2*h)/((0.203-h)*(9.45-h)),1,0.3/h]

/-- Catalysis can exceed any given multiple of growth at fixed flux. -/
theorem turnover {h : ℝ} (hh : 0 < h) (hu : h ≤ 0.003) :
    let k := fluxRates h
    let x := fluxState h
    Growth.PositiveSteady k 1 1 35 x ∧ Global k 1 1 35 ∧
    x 6 + x 7 = 0.27 * 35 ∧ 16 * x 7 ≤ x 0 ∧ k 10 = 0.3 / h ∧
    k 10 * x 7 = 0.3 ∧ 4 < ratio k ∧
    1 < (x 0 + x 7) / (x 0 + x 7 + x 1) * ratio k := by
  intro k x
  have ha : 0 < 0.203 - h := by linarith
  have hy : 0 < 9.45 - h := by linarith
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> dsimp [k,fluxRates] <;> positivity
  have hx : Growth.PositiveSteady k 1 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> norm_num [x,fluxState] <;> linarith
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> simp [x,fluxState,k,fluxRates] <;> field_simp <;> ring
  have hf : k 10 * x 7 = 0.3 := div_mul_cancel₀ _ hh.ne'
  refine ⟨hx,?_,?_⟩
  · apply transfer hk zero_lt_one one_pos hx
    · norm_num
    · norm_num [x,fluxState]
    · norm_num [x,fluxState]
    · norm_num [x,fluxState]; linarith
    rw [mul_assoc,hf]
    norm_num [x,fluxState,k,fluxRates]
  simp only [hf, true_and]
  norm_num [x,fluxState,k,fluxRates,ratio]; linarith

end LeanTheory.CRN.Design.Critical.Copy.Center.Facet
