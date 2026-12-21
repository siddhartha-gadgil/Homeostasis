/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenTightGlobal

/-! # Arbitrary competition and donor dominance together -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set


def tightState (u : ℝ) : State :=
  ![0.9997-2*u,u,u,0.0001,25.5499,0.0001,9.4499,0.0001]

def tightRates (n u : ℝ) : Fin 11 → ℝ :=
  let a := 0.9997-2*u
  let f := (n+10.4502)/u
  let z := 1+10.4502/n
  ![(z-a-0.0001)/a,z/u,f+2,1,f,(n+10.4502)/(0.0001*25.5499),1,(n+10.45)/0.0001,
    (n+1.0002)/(a*9.4499),1,10000*(n+1)]

/-- Keeping the concentrations fixed leaves the productive competition ratio arbitrary. -/
theorem tight_family {n u : ℝ} (hn : 0 < n) (hu : 0 < u) (hu' : u ≤ 0.00005) :
    let x := tightState u
    let k := tightRates n u
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 x ∧ Global k 1 1 35 ∧
      loadRatio k 1 = n ∧ x 6 + x 7 = 0.27 * 35 ∧
      k 10 * x 7 = n+1 ∧ x 1 + x 2 < 20 * (x 3 + x 5) := by
  intro x k
  have ha : 0 < 0.9997 - 2*u := by linarith only [hu']
  have hb : 0 < 1+10.4502/n - (0.9997 - 2*u) - 0.0001 := by
    linarith only [hu,div_pos (show (0:ℝ) < 10.4502 by norm_num) hn]
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> dsimp [k,tightRates] <;> positivity
  have hx : Growth.PositiveSteady k 1 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> dsimp [x,tightState] <;> positivity
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> dsimp [x,tightState,k,tightRates] <;> field_simp <;> ring_nf
  have he : loadRatio k 1 = n := by
    unfold loadRatio
    rw [div_eq_iff (mul_pos (hk 1) (add_pos (add_pos (hk 3) (hk 4)) zero_lt_one)).ne']
    dsimp [k,tightRates]
    field_simp
    ring
  have hg : Global k 1 1 35 := by
    apply tight_global hk zero_lt_one zero_lt_one hx
    all_goals norm_num [x,tightState]
    linarith only [hu']
  refine ⟨hk,hx,hg,he,?_,?_,?_⟩
  all_goals norm_num [x,tightState,k,tightRates]
  all_goals linarith only [hu']

theorem tight_unbounded {n : ℝ} (hn : 0 < n) (B : ℝ) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 0.00005 ∧
      Growth.PositiveSteady (tightRates n u) 1 1 35 (tightState u) ∧
      Global (tightRates n u) 1 1 35 ∧ loadRatio (tightRates n u) 1 = n ∧
      B * (tightState u 1 + tightState u 2) < tightState u 3 + tightState u 5 := by
  let u := 0.00005 / (1 + |B|)
  have hu : 0 < u := by unfold u; positivity
  have he : u * (1 + |B|) = 0.00005 := div_mul_cancel₀ _ (by positivity)
  have hu' : u ≤ 0.00005 := by linarith only [he,mul_nonneg hu.le (abs_nonneg B)]
  obtain ⟨_,hx,hg,hk,_⟩ := tight_family hn hu hu'
  refine ⟨u,hu,hu',hx,hg,hk,?_⟩
  dsimp [tightState]
  linarith only [he,hu,mul_le_mul_of_nonneg_left (le_abs_self B) hu.le]

end LeanTheory.CRN.Design.Critical.Driven
