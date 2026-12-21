/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenPassageGlobal

/-! # Arbitrary competition and donor dominance together -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set


def passageState (u : ℝ) : State :=
  ![0.991-2*u,u,u,0.003,25.547,0.003,9.447,0.003]

def passageRates (n u : ℝ) : Fin 11 → ℝ :=
  let a := 0.991-2*u
  let f := (n+10.456)/u
  let z := 1+10.456/n
  ![(z-a-0.003)/a,z/u,f+2,1,f,(n+10.456)/(0.003*25.547),1,(n+10.45)/0.003,
    (n+1.006)/(a*9.447),1,(n+1)/0.003]

/-- Keeping the concentrations fixed leaves the productive competition ratio arbitrary. -/
theorem passage_family {n u : ℝ} (hn : 0 < n) (hu : 0 < u) (hu' : u ≤ 0.0004) :
    let x := passageState u
    let k := passageRates n u
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 x ∧ Global k 1 1 35 ∧
      loadRatio k 1 = n ∧ x 6 + x 7 = 0.27 * 35 ∧
      k 10 * x 7 = n+1 ∧ 1.0005 * x 0 < 1 ∧ x 1 + x 2 < 20 * (x 3 + x 5) := by
  intro x k
  have ha : 0 < 0.991 - 2*u := by linarith only [hu']
  have hb : 0 < 1+10.456/n - (0.991 - 2*u) - 0.003 := by
    linarith only [hu,div_pos (show (0:ℝ) < 10.456 by norm_num) hn]
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> dsimp [k,passageRates] <;> positivity
  have hx : Growth.PositiveSteady k 1 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> dsimp [x,passageState] <;> positivity
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> dsimp [x,passageState,k,passageRates] <;> field_simp <;> ring_nf
  have he : loadRatio k 1 = n := by
    unfold loadRatio
    rw [div_eq_iff (mul_pos (hk 1) (add_pos (add_pos (hk 3) (hk 4)) zero_lt_one)).ne']
    dsimp [k,passageRates]
    field_simp
    ring
  have hg : Global k 1 1 35 := by
    apply passage_global hk zero_lt_one zero_lt_one hx
    all_goals norm_num [x,passageState]
    linarith only [hu']
  refine ⟨hk,hx,hg,he,?_,?_,?_,?_⟩
  all_goals norm_num [x,passageState,k,passageRates]
  all_goals linarith only [hu',hu]

theorem passage_unbounded {n : ℝ} (hn : 0 < n) (B : ℝ) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 0.0004 ∧
      Growth.PositiveSteady (passageRates n u) 1 1 35 (passageState u) ∧
      Global (passageRates n u) 1 1 35 ∧ loadRatio (passageRates n u) 1 = n ∧
      B * (passageState u 1 + passageState u 2) < passageState u 3 + passageState u 5 := by
  let u := 0.0004 / (1 + |B|)
  have hu : 0 < u := by unfold u; positivity
  have he : u * (1 + |B|) = 0.0004 := div_mul_cancel₀ _ (by positivity)
  have hu' : u ≤ 0.0004 := by linarith only [he,mul_nonneg hu.le (abs_nonneg B)]
  obtain ⟨_,hx,hg,hk,_⟩ := passage_family hn hu hu'
  refine ⟨u,hu,hu',hx,hg,hk,?_⟩
  dsimp [passageState]
  linarith only [he,hu,mul_le_mul_of_nonneg_left (le_abs_self B) hu.le]

end LeanTheory.CRN.Design.Critical.Driven
