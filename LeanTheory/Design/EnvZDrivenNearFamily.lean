/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenNearGlobal

/-! # Arbitrary competition and donor dominance together -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set


def nearState (u : ℝ) : State :=
  ![0.945-2*u,u,u,0.0175,25.5325,0.0175,9.43,0.02]

def nearRates (n u : ℝ) : Fin 11 → ℝ :=
  let a := 0.945-2*u
  let f := (n+10.485)/u
  let z := 1+10.485/n
  ![(z-a-0.02)/a,z/u,f+2,1,f,(n+10.485)/(0.0175*25.5325),1,(n+10.45)/0.0175,
    (n+1.04)/(a*9.43),1,(n+1)/0.02]

/-- Keeping the concentrations fixed leaves the productive competition ratio arbitrary. -/
theorem near_family {n u : ℝ} (hn : 0 < n) (hu : 0 < u) (hu' : u ≤ 0.0005) :
    let x := nearState u
    let k := nearRates n u
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 x ∧ Global k 1 1 35 ∧
      loadRatio k 1 = n ∧ x 6 + x 7 = 0.27 * 35 ∧
      k 10 * x 7 = n+1 ∧ 1.01 * x 0 < 1 ∧
      x 0 * (x 6 + x 7) < 8 * 35 * (x 7 + 2 * (x 3 + x 5)) ∧
      x 1 + x 2 < 20 * (x 3 + x 5) := by
  intro x k
  have ha : 0 < 0.945 - 2*u := by linarith only [hu']
  have hb : 0 < 1+10.485/n - (0.945 - 2*u) - 0.02 := by
    linarith only [hu,div_pos (show (0:ℝ) < 10.485 by norm_num) hn]
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> dsimp [k,nearRates] <;> positivity
  have hx : Growth.PositiveSteady k 1 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> dsimp [x,nearState] <;> positivity
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> dsimp [x,nearState,k,nearRates] <;> field_simp <;> ring_nf
  have he : loadRatio k 1 = n := by
    unfold loadRatio
    rw [div_eq_iff (mul_pos (hk 1) (add_pos (add_pos (hk 3) (hk 4)) zero_lt_one)).ne']
    dsimp [k,nearRates]
    field_simp
    ring
  have hg : Global k 1 1 35 := by
    apply near_global hk zero_lt_one zero_lt_one hx
    all_goals norm_num [x,nearState]
    linarith only [hu']
  refine ⟨hk,hx,hg,he,?_,?_,?_,?_,?_⟩
  all_goals norm_num [x,nearState,k,nearRates]
  all_goals linarith only [hu',hu]

theorem near_unbounded {n : ℝ} (hn : 0 < n) (B : ℝ) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 0.0005 ∧
      Growth.PositiveSteady (nearRates n u) 1 1 35 (nearState u) ∧
      Global (nearRates n u) 1 1 35 ∧ loadRatio (nearRates n u) 1 = n ∧
      B * (nearState u 1 + nearState u 2) < nearState u 3 + nearState u 5 := by
  let u := 0.0005 / (1 + |B|)
  have hu : 0 < u := by unfold u; positivity
  have he : u * (1 + |B|) = 0.0005 := div_mul_cancel₀ _ (by positivity)
  have hu' : u ≤ 0.0005 := by linarith only [he,mul_nonneg hu.le (abs_nonneg B)]
  obtain ⟨_,hx,hg,hk,_⟩ := near_family hn hu hu'
  refine ⟨u,hu,hu',hx,hg,hk,?_⟩
  dsimp [nearState]
  linarith only [he,hu,mul_le_mul_of_nonneg_left (le_abs_self B) hu.le]

end LeanTheory.CRN.Design.Critical.Driven
