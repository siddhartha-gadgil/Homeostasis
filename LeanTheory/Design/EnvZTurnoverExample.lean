/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZUniform

/-! # An equilibrium family beyond the competition and growth bounds -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

/-- The two ADP-side concentrations are u. Total sensor is one and
six of thirty regulator units are phosphorylated. -/
def rareState (u : ℝ) : Fin 8 → ℝ :=
  ![u, 2/5 - 2*u, 1/5, 1/5, 119/5, 1/5, 6-u, u]

/-- Balanced kinetic family at dilution one. -/
def rareRates (u : ℝ) : Fin 11 → ℝ :=
  ![300, 302*u/(2/5-2*u), (34+5*u)/(5*(2/5-2*u)), 1, 32+5*u,
    (32+5*u)/(119/5), 1, 30+5*u, 6/(6-u), 4, 1]

/-- The family is strictly positive and satisfies all eight steady
balances and both prescribed totals. -/
theorem rare_balances (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1 / 1000) :
    (∀ i, 0 < rareRates u i) ∧ Growth.PositiveSteady (rareRates u) 1 1 30 (rareState u) ∧
    envzCons (rareState u) = ![1, 30] ∧ rareState u 6 + rareState u 7 = 1 / 5 * 30 := by
  have hz : 0 < 2/5 - 2*u := by linarith
  have hy : 0 < 6-u := by linarith
  have hz' : 0 < 1-u*5 := by linarith
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [rareRates] <;> (first | positivity | linarith)
  · intro i
    fin_cases i <;> norm_num [rareState] <;> (first | positivity | linarith)
  · unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> simp only [rareRates,rareState,Fin.isValue,Fin.reduceFinMk,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] <;> field_simp <;> ring_nf
    field_simp
    ring
  · funext i
    fin_cases i <;> norm_num [envzCons,rareState] <;> ring
  · norm_num [rareState]


/-- The release alternative holds for arbitrarily large competition
ratios, while the old growth condition fails throughout the family. -/
theorem rare_test (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1 / 1000) :
    turnoverTest (rareRates u) 30 ∧ 1 / (50 * u) ≤ ratio (rareRates u) ∧
      6 / 5 < ratio (rareRates u) + 9 * (1 / (rareRates u 9 + rareRates u 10)) := by
  let k := rareRates u
  have hk : ∀ i, 0 < k i := (rare_balances u hu hu').1
  have hz : 0 < 2/5 - 2*u := by linarith
  have hy : 0 < 6-u := by linarith
  have hC : k 2 ≤ 18 := by
    change (34+5*u)/(5*(2/5-2*u)) ≤ 18
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hF : k 4 ≤ 33 := by change 32+5*u ≤ 33; linarith
  have hJ : k 7 ≤ 31 := by change 30+5*u ≤ 31; linarith
  let ν := ceiling (k 2) (k 3) (k 4) (k 7)
  have hp := mul_pos (hk 2) (hk 4)
  have hq := mul_pos (add_pos (add_pos (hk 2) (hk 3)) (hk 4)) (hk 7)
  have hν : 0 < ν := div_pos (mul_pos hp (hk 7)) (add_pos hq hp)
  have hb : ν ≤ 9 := by
    apply (div_le_iff₀ (add_pos hq hp)).mpr
    linarith only [mul_le_mul_of_nonneg_right hC (mul_pos (hk 4) (hk 7)).le,
      mul_le_mul_of_nonneg_right hF (mul_pos (hk 2) (hk 7)).le,
      mul_le_mul_of_nonneg_right hJ hp.le,mul_pos (hk 3) (hk 7),mul_pos hp (hk 7)]
  have hH : k 8 * (3 / 10 * 30) ≤ 10 := by
    change 6/(6-u) * (3 / 10 * 30) ≤ 10
    rw [div_mul_eq_mul_div,div_le_iff₀ hy]
    linarith
  have hr : 1 / (50 * u) ≤ ratio k := by
    change 1 / (50 * u) ≤ ((34+5*u)/(5*(2/5-2*u))) * (32+5*u) /
      ((302*u/(2/5-2*u)) * (1+(32+5*u)))
    field_simp
    rw [mul_right_comm _ (1 - u * 5),mul_div_cancel_right₀ _ (by linarith : 1 - u * 5 ≠ 0)]
    nlinarith
  refine ⟨Or.inr ?_,hr,?_⟩
  · change (ν + k 8 * (3 / 10 * 30) * ((1+ν)/(4+1))) / 300 +
      max 0 ((1+ν)/(4+1)-1) ≤ 6/5
    have h₁ := mul_le_mul hH (show (1+ν)/(4+1) ≤ 2 by linarith)
      (by positivity) (by norm_num)
    have h₂ : max 0 ((1+ν)/(4+1)-1) ≤ 1 := max_le zero_le_one (by linarith)
    linarith
  · change 6 / 5 < ratio k + 9 * (1 / (4 + 1))
    linarith [show 0 < 1 / (50 * u) by positivity]

/-- No finite upper bound on the competition ratio is implied by the
new stability domain, even at fixed growth, totals and phosphorylation. -/
theorem unbounded_competition (M : ℝ) :
    ∃ (k : Fin 11 → ℝ) (x : Fin 8 → ℝ), (∀ i, 0 < k i) ∧
      Growth.PositiveSteady k 1 1 30 x ∧ envzCons x = ![1, 30] ∧
      x 6 + x 7 = 1 / 5 * 30 ∧ turnoverTest k 30 ∧ M < ratio k ∧
      6 / 5 < ratio k + 9 * (1 / (k 9 + k 10)) := by
  let u := 1 / (50 * (|M| + 20))
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1 / 1000 := by
    unfold u
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [abs_nonneg M]
  obtain ⟨hk,hx,tx,hf⟩ := rare_balances u hu hu'
  obtain ⟨ht,hr,hg⟩ := rare_test u hu hu'
  refine ⟨_,_,hk,hx,tx,hf,ht,lt_of_lt_of_le ?_ hr,hg⟩
  rw [show 1 / (50 * u) = |M| + 20 by
    unfold u
    have h : 0 < |M| + 20 := by positivity
    field_simp]
  linarith [le_abs_self M]

end LeanTheory.CRN.Design.Sensor
