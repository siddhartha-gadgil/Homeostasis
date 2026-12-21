/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZRemovalTest

/-! # An equilibrium family beyond the competition and growth bounds -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

/-- The two ADP-side concentrations are u. Total sensor is one and
six of thirty regulator units are phosphorylated. -/
def fastBranchState (u : ℝ) : Fin 8 → ℝ :=
  ![u, u, u, 1-5*u, 24-u, u, 6-u, u]

/-- Balanced kinetic family at dilution one. -/
def fastBranchRates (u : ℝ) : Fin 11 → ℝ :=
  ![100, 102, (7+48*u)/u, 1, (7+46*u)/u,
    (6+52*u)/((1-5*u)*(24-u)), 1, (6+50*u)/u, 61/(6-u), 10, 50]

/-- The family is strictly positive and satisfies all eight steady
balances and both prescribed totals. -/
theorem fastBranch_balances (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1 / 1000) :
    (∀ i, 0 < fastBranchRates u i) ∧
    Growth.PositiveSteady (fastBranchRates u) 1 1 30 (fastBranchState u) ∧
    envzCons (fastBranchState u) = ![1, 30] ∧
    fastBranchState u 6 + fastBranchState u 7 = 1 / 5 * 30 := by
  have hz : 0 < 24-u := by linarith
  have hy : 0 < 6-u := by linarith
  have hz' : 0 < 1-5*u := by linarith
  have hw : 0 < 1-u*5 := by linarith
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [fastBranchRates] <;> (first | positivity | linarith)
  · intro i
    fin_cases i <;> norm_num [fastBranchState] <;> (first | positivity | linarith)
  · unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> simp only [fastBranchRates,fastBranchState,Fin.isValue,Fin.reduceFinMk,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] <;> field_simp <;> ring_nf
  · funext i
    fin_cases i <;> norm_num [envzCons,fastBranchState] <;> ring
  · norm_num [fastBranchState]



theorem fastBranch_test (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1 / 1000) :
    let k := fastBranchRates u
    removalTest k 1 1 30 (1/5) ∧ 1 / (20*u) ≤ ratio k ∧
      1 / u ≤ ceiling (k 2) (k 3) (k 4) (k 7) := by
  intro k
  refine ⟨?_,?_,?_⟩
  · apply removal_pair k 1 1 30 (1/5) 7 (fastBranch_balances u hu hu').1
      (by norm_num) (by norm_num [loadRate]) (by norm_num [k,fastBranchRates])
    have hy : 0 < 6-u := by linarith
    norm_num [k,fastBranchRates]
    field_simp
    linarith
  · norm_num [k,fastBranchRates,ratio]
    field_simp
    nlinarith
  · norm_num [k,fastBranchRates,ceiling]
    field_simp
    linarith only [hu,sq_nonneg u,pow_pos hu 3]


/-- Neither previous route to the potential width applies. -/
theorem fastBranch_strict (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1 / 1000) :
    let k := fastBranchRates u
    ¬ (ratio k + 9 * (1 / (k 9 + k 10)) ≤ 6 / 5 ∨ turnoverTest k 30) := by
  intro k
  obtain ⟨_,hr,hv⟩ := fastBranch_test u hu hu'
  have hα : 50 ≤ ratio k := le_trans
    ((le_div_iff₀ (by positivity : 0 < 20*u)).mpr (by linarith)) hr
  let ν := ceiling (k 2) (k 3) (k 4) (k 7)
  have hn : 1000 ≤ ν := le_trans ((le_div_iff₀ hu).mpr (by linarith)) hv
  have hk := (fastBranch_balances u hu hu').1
  have hK := add_pos (hk 9) (hk 10)
  rintro (he|⟨he,_⟩|he)
  · linarith only [hα,he,one_div_pos.mpr hK]
  · linarith only [hα,he]
  · have hp : 0 ≤ k 8 * (3 / 10 * 30) * ((k 10 + ν) / (k 9 + k 10)) :=
      mul_nonneg (mul_nonneg (hk 8).le (by norm_num))
        (div_nonneg (add_nonneg (hk 10).le (by linarith)) hK.le)
    have hh : (ν + k 8 * (3 / 10 * 30) * ((k 10 + ν) / (k 9 + k 10))) / k 0 ≤ 6 / 5 :=
      (le_add_of_nonneg_right (le_max_left _ _)).trans he
    have ha : k 0 = 100 := rfl
    linarith only [(div_le_iff₀ (hk 0)).mp hh,ha,hp,hn]

end LeanTheory.CRN.Design.Sensor
