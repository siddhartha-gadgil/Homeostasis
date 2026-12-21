/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenMixedGlobal

/-! # Unbounded ratio of donor to free plus ATP-bound sensor -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set


def mixedState (u : ℝ) : State :=
  ![0.993-2*u,u,u,0.003,25.547,0.003,9.449,0.001]

def mixedRates (u : ℝ) : Fin 11 → ℝ :=
  let a := 0.993-2*u
  let f := 1009.456/u
  ![(1.999-a)/a,2/u,f+2,1,f,1009.456/(0.003*25.547),1,1009.45/0.003,
    1000.002/(a*9.449),1,1000000]

/-- Fixed positive growth, output, transfer flux, removal flux and capture ratio. -/
theorem mixed_family {u : ℝ} (hu : 0 < u) (hu' : u ≤ 0.0005) :
    let x := mixedState u
    let k := mixedRates u
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 x ∧ Global k 1 1 35 ∧
      loadRatio k 1 = 504.728 ∧ x 6 + x 7 = 0.27 * 35 ∧
      k 7 * x 5 = 1009.45 ∧ k 10 * x 7 = 1000 ∧ x 1 + x 2 < 20 * (x 3 + x 5) := by
  intro x k
  have ha : 0 < 0.993 - 2*u := by linarith only [hu']
  have hb : 0 < 1.999 - (0.993 - 2*u) := by linarith only [hu]
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> dsimp [k,mixedRates] <;> positivity
  have hx : Growth.PositiveSteady k 1 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> dsimp [x,mixedState] <;> positivity
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> dsimp [x,mixedState,k,mixedRates] <;> field_simp <;> ring_nf
  have he : loadRatio k 1 = 504.728 := by
    unfold loadRatio
    rw [div_eq_iff (mul_pos (hk 1) (add_pos (add_pos (hk 3) (hk 4)) zero_lt_one)).ne']
    dsimp [k,mixedRates]
    ring
  have hg : Global k 1 1 35 := by
    apply mixed_global hk zero_lt_one zero_lt_one hx
    all_goals norm_num [x,mixedState,he]
    linarith only [hu']
  refine ⟨hk,hx,hg,he,?_,?_,?_,?_⟩
  all_goals norm_num [x,mixedState,k,mixedRates]
  linarith only [hu']

theorem mixed_unbounded (B : ℝ) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 0.0005 ∧
      Growth.PositiveSteady (mixedRates u) 1 1 35 (mixedState u) ∧
      Global (mixedRates u) 1 1 35 ∧
      B * (mixedState u 1 + mixedState u 2) < mixedState u 3 + mixedState u 5 := by
  let u := 0.0005 / (1 + |B|)
  have hu : 0 < u := by unfold u; positivity
  have he : u * (1 + |B|) = 0.0005 := div_mul_cancel₀ _ (by positivity)
  have hu' : u ≤ 0.0005 := by linarith only [he,mul_nonneg hu.le (abs_nonneg B)]
  obtain ⟨_,hx,hg,_⟩ := mixed_family hu hu'
  refine ⟨u,hu,hu',hx,hg,?_⟩
  dsimp [mixedState]
  linarith only [he,hu,mul_le_mul_of_nonneg_left (le_abs_self B) hu.le]

end LeanTheory.CRN.Design.Critical.Driven
