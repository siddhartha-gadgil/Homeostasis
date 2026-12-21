/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenBalancedGlobal

/-! # Nearly all sensor can occupy the donor branch -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

/-- Fix the total phosphorylated output while depleting both nucleotide pools. -/
def richState (u : ℝ) : State :=
  ![u^2,u,u,0.6-2*u-1.04*u^2,25.15,0.4,9.45-0.04*u^2,0.04*u^2]

/-- Keep the ATP supply at 31 and make ADP release as fast as ATP exit. -/
def richRates (u : ℝ) : Fin 11 → ℝ :=
  let p := 0.6-2*u-1.04*u^2
  let o := 20.55+2*u+1.04*u^2
  ![1+31/u,31+2.04*u,2+31/u,1,31/u,(o+10.25)/(p*25.15),1,(o+9.45)/0.4,
    (o+0.08*u^2)/(u^2*(9.45-0.04*u^2)),1,o/(0.04*u^2)]

/-- A positive steady state with over 97 percent donor occupancy. -/
theorem rich_family {u : ℝ} (hu : 0 < u) (hu' : u ≤ 0.01) :
    let x := richState u
    let k := richRates u
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 x ∧ Global k 1 1 35 ∧
      0.9 ≤ u * loadRatio k 1 ∧ x 6 + x 7 = 0.27 * 35 ∧
      1 - 3*u < x 3 + x 5 ∧ k 10 * x 7 > 20 ∧ x 7 = 0.04 * x 0 := by
  intro x k
  have hu₂ : u^2 ≤ 0.01 * u := by linarith only [mul_le_mul_of_nonneg_right hu' hu.le]
  have hp : 0 < 0.6-2*u-1.04*u^2 := by linarith only [hu',hu₂]
  have hy : 0 < 9.45-0.04*u^2 := by linarith only [hu',hu₂]
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> dsimp [k,richRates] <;> positivity
  have hx : Growth.PositiveSteady k 1 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> dsimp [x,richState] <;> positivity
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> dsimp [x,richState,k,richRates] <;>
      field_simp (disch := first | positivity | linarith only [hu,hu',hu₂]) <;> ring
  have hn : 0.9 ≤ u * loadRatio k 1 := by
    have hf : loadRatio k 1 * (31+2.04*u) = 31/u := by
      have hb : k 1 = 31+2.04*u := rfl
      rw [← hb,(load_eq hk zero_lt_one hx).2.1]
      dsimp [k,richRates]
      field_simp
      ring
    apply le_of_mul_le_mul_right _ (show 0 < 31+2.04*u by positivity)
    linarith only [congrArg (fun t => u*t) hf,mul_div_cancel₀ (31:ℝ) hu.ne',hu']
  have hg : Global k 1 1 35 := by
    apply balanced_global hk zero_lt_one zero_lt_one hx
    case hn =>
      apply le_of_mul_le_mul_left _ hu
      linarith only [hn,hu']
    all_goals norm_num [x,richState,k,richRates]
  refine ⟨hk,hx,hg,hn,?_,?_,?_,rfl⟩
  · dsimp [x,richState]
    ring
  · dsimp [x,richState]
    linarith only [hu,hu₂]
  dsimp [x,k,richState,richRates]
  field_simp
  nlinarith only [hu,sq_nonneg u]

/-- The donor fraction approaches one with unbounded competition. -/
theorem rich_limit {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 0.01 ∧
      Growth.PositiveSteady (richRates u) 1 1 35 (richState u) ∧
      Global (richRates u) 1 1 35 ∧
      1 - ε < richState u 3 + richState u 5 ∧ B < loadRatio (richRates u) 1 := by
  let u := min (ε/3) (0.01/(1+|B|))
  have hu : 0 < u := by unfold u; positivity
  have hi : u ≤ ε/3 := min_le_left _ _
  have he : u * (1+|B|) ≤ 0.01 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hu' : u ≤ 0.01 := by linarith only [he,mul_nonneg hu.le (abs_nonneg B)]
  obtain ⟨_,hx,hg,hn,_,hd,_⟩ := rich_family hu hu'
  refine ⟨u,hu,hu',hx,hg,by linarith only [hd,hi],?_⟩
  apply lt_of_mul_lt_mul_left _ hu.le
  linarith only [he,hu,hn,mul_le_mul_of_nonneg_left (le_abs_self B) hu.le]

end LeanTheory.CRN.Design.Critical.Driven
