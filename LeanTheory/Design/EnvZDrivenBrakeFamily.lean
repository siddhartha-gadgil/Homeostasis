/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenBrakePools

/-! # Catalytic loss can dominate dilution of phosphorylated regulator -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

def brakeState (u : ℝ) : State :=
  ![0.5-8*u,0.25,0.25,u,35-4201*u,u,4194*u,6*u]

def brakeRates (u : ℝ) : Fin 11 → ℝ :=
  ![1,4*(1-10*u),4*(11+4202*u)+2,1,4*(11+4202*u),
    (11+4202*u)/(u*(35-4201*u)),1,(11+4200*u)/u,(11+12*u)/((0.5-8*u)*(4194*u)),
    1,11/(6*u)]

/-- At fixed totals and fixed positive removal flux the entire output
range up to thirty percent is attained. -/
theorem brake_family {u : ℝ} (hu : 0 < u) (hb : u ≤ 0.0025) :
    let k := brakeRates u
    let x := brakeState u
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 x ∧ Global k 1 1 35 ∧
      x 6 + x 7 = 4200*u ∧ k 10 * x 7 = 11 ∧ x 6 + x 7 < k 10 * x 7 := by
  intro k x
  have ha : 0 < 0.5-8*u := by linarith
  have hr : 0 < 35-4201*u := by linarith
  have ht : 0 < 1-10*u := by linarith
  have ho := div_mul_cancel₀ 11 (show 6*u ≠ 0 by positivity)
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> dsimp [k,brakeRates] <;> positivity
  have hx : Growth.PositiveSteady k 1 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> dsimp [x,brakeState] <;> positivity
    unfold Growth.Steady
    rw [envz_field]
    have hj := div_mul_cancel₀ (11+4200*u) hu.ne'
    have hp := div_mul_cancel₀ (11+4202*u) (mul_pos hu hr).ne'
    have hs := div_mul_cancel₀ (11+12*u) (mul_pos ha (show 0 < 4194*u by positivity)).ne'
    intro i
    fin_cases i <;> dsimp [x,brakeState,k,brakeRates] <;> linarith only [hj,hp,hs,ho]
  refine ⟨hk,hx,?_,?_,ho,?_⟩
  · apply brake_pools hk zero_lt_one zero_lt_one hx
    · have := hk 4
      change (1:ℝ) ≤ 1 + k 4
      linarith
    · norm_num
    all_goals dsimp [x,brakeState,k,brakeRates]; linarith only [hu,hb,ho,
      mul_le_mul_of_nonneg_right hb hu.le]
  · dsimp [x,brakeState]; ring
  dsimp [x,brakeState,k,brakeRates]
  linarith only [ho,hb]

theorem brake_fraction {f : ℝ} (hf : 0 < f) (hb : f ≤ 0.30) :
    ∃ (k : Fin 11 → ℝ) (x : State), (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 x ∧
      Global k 1 1 35 ∧ x 6 + x 7 = f * 35 ∧ k 10 * x 7 = 11 ∧ x 6 + x 7 < k 10 * x 7 := by
  obtain ⟨hk,hx,hg,hp,ho,hl⟩ := brake_family (u := f/120) (by positivity) (by linarith)
  exact ⟨_,_,hk,hx,hg,hp.trans (by ring),ho,hl⟩

theorem brake_unbounded (B : ℝ) :
    ∃ (k : Fin 11 → ℝ) (x : State), (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 x ∧
      Global k 1 1 35 ∧ k 10 * x 7 = 11 ∧ B * (x 6 + x 7) < k 10 * x 7 := by
  let f := 0.30 / (1 + |B|)
  have hf : 0 < f := by unfold f; positivity
  have he : f * (1 + |B|) = 0.30 := div_mul_cancel₀ _ (by positivity)
  have hh := mul_nonneg hf.le (abs_nonneg B)
  obtain ⟨k,x,hk,hx,hg,hp,ho,_⟩ := brake_fraction hf (by linarith only [he,hh])
  refine ⟨k,x,hk,hx,hg,ho,?_⟩
  rw [hp,ho]
  linarith only [he,hf,mul_le_mul_of_nonneg_left (le_abs_self B) hf.le]

end LeanTheory.CRN.Design.Critical.Driven
