/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZStockGlobal

/-! # Slow ADP exchange with bounded growth replacement -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Filters

open Phase Sensor

/-- A sufficient comparison using only the ratio of ADP capture to
release and the removal branch, with growth competing against capture. -/
theorem slow_capture {k : Fin 11 → ℝ} {m E R f : ℝ} (hk : ∀ i, 0 < k i)
    (hm : 0 < m) (hE : 0 < E) (hR : 30 * E ≤ R) (hf : 0 ≤ f * R)
    (hd : loadRate m E R f ≤ k 9)
    (ha : 5 * k 1 * (loadRate m E R f + k 8 * (f * R)) ≤ 3 * k 0 * m) :
    stockTest k m E R f := by
  let d := stockRate k m E R f
  let w := (k 10 + d) / (k 9 + k 10)
  let H := k 8 * (f * R)
  let V := loadRate m E R f + H
  have hH := mul_nonneg (hk 8).le hf
  have hv : 0 ≤ V := add_nonneg
    (div_nonneg (mul_nonneg hm.le (add_nonneg hf hE.le)) hE.le) hH
  have h₁ : d ≤ loadRate m E R f := min_le_left _ _
  have hw : w ≤ 1 := (div_le_one (add_pos (hk 9) (hk 10))).mpr (by linarith)
  have hu : min (Sensor.ratio k) ((d + H * w) / k 0) + max 0 (w-1) ≤ V / k 0 := by
    rw [max_eq_left (by linarith : w-1 ≤ 0),add_zero]
    exact (min_le_right _ _).trans (div_le_div_of_nonneg_right
      (add_le_add h₁ (mul_le_of_le_one_right hH hw)) (hk 0).le)
  let K := k 9 + k 10 + m
  let W := K + k 8 * R
  have hK : 0 < K := add_pos (add_pos (hk 9) (hk 10)) hm
  have hW : 0 < W := add_pos hK (mul_pos (hk 8) (by linarith))
  have hD := add_pos (mul_pos (add_pos (hk 1) hm) hW) (mul_pos (hk 0) hK)
  have hs : adpFraction k m R ≤ k 1 / m := by
    apply (div_le_div_iff₀ hD hm).mpr
    linarith only [mul_nonneg (hk 1).le
      (add_nonneg (mul_pos (hk 1) hW).le (mul_pos (hk 0) hK).le)]
  have hz : 0 ≤ min 1 (2 * adpFraction k m R) := le_min zero_le_one
    (mul_nonneg (by norm_num) (div_nonneg (mul_pos (hk 1) hW).le hD.le))
  have ht : V / k 0 * (2 * (k 1 / m)) ≤ 6 / 5 := by
    have h₀ := hk 0
    field_simp
    change 5 * k 1 * V ≤ 3 * k 0 * m at ha
    linarith only [ha]
  have hc := (mul_le_mul hu ((min_le_right _ _).trans
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2))) hz
    (div_nonneg hv (hk 0).le)).trans ht
  unfold H w d at hc
  unfold stockTest
  dsimp only
  rw [← mul_assoc]
  linarith only [hR,mul_le_mul_of_nonneg_right hc hE.le]

/-- The two ADP-side concentrations are u². Total sensor is one and
six of thirty regulator units are phosphorylated. -/
def slowADPState (u : ℝ) : Fin 8 → ℝ :=
  ![u^2, 2/5-2*u^2, 1/5, 1/5, 119/5, 1/5, 6-u^2, u^2]

/-- Balanced kinetic family at dilution one. -/
def slowADPRates (u : ℝ) : Fin 11 → ℝ :=
  ![u, (u+2)*u^2/(2/5-2*u^2), (34/5+50*u^2)/(2/5-2*u^2), 1, 32+250*u^2,
    (32+250*u^2)/(119/5), 1, 30+250*u^2, 61/(6-u^2), 10, 50]

/-- The family is strictly positive and satisfies all eight steady
balances and both prescribed totals. -/
theorem slowADP_balances (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1 / 10000) :
    (∀ i, 0 < slowADPRates u i) ∧
    Growth.PositiveSteady (slowADPRates u) 1 1 30 (slowADPState u) ∧
    envzCons (slowADPState u) = ![1, 30] ∧
    slowADPState u 6 + slowADPState u 7 = 1 / 5 * 30 := by
  have hz : 0 < 2/5-2*u^2 := by nlinarith
  have hy : 0 < 6-u^2 := by nlinarith
  have hw : 0 < 1-u^2*5 := by nlinarith
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [slowADPRates] <;> (first | positivity | linarith)
  · intro i
    fin_cases i <;> norm_num [slowADPState] <;> (first | positivity | linarith)
  · unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> simp only [slowADPRates,slowADPState,Fin.isValue,Fin.reduceFinMk,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] <;> field_simp <;> ring_nf
    field_simp
    ring
  · funext i
    fin_cases i <;> norm_num [envzCons,slowADPState] <;> ring
  · norm_num [slowADPState]



/-- Both directions of nucleotide exchange may be slow simultaneously.
All four earlier measured-pool alternatives fail. -/
theorem slowADP_strict (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1 / 10000) :
    let k := slowADPRates u
    stockTest k 1 1 30 (1/5) ∧
      ¬ (Sensor.ratio k + 9 * (1 / (k 9 + k 10)) ≤ 6 / 5 ∨
        turnoverTest k 30 ∨ removalTest k 1 1 30 (1/5)) := by
  intro k
  have hk : ∀ i, 0 < k i := (slowADP_balances u hu hu').1
  have hz : 0 < 2/5 - 2*u^2 := by nlinarith
  have hy : 0 < 6-u^2 := by nlinarith
  have ha : k 0 = u := rfl
  have hb : k 1 ≤ 10*u^2 := by
    change (u+2)*u^2/(2/5-2*u^2) ≤ _
    rw [div_le_iff₀ hz]
    have h : u+2 ≤ 10*(2/5-2*u^2) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg u)]
  have h₈ : 1 ≤ k 8 ∧ k 8 ≤ 12 := by
    change 1 ≤ 61/(6-u^2) ∧ 61/(6-u^2) ≤ 12
    rw [le_div_iff₀ hy,div_le_iff₀ hy]
    constructor <;> nlinarith
  constructor
  · apply slow_capture hk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [loadRate,k,slowADPRates])
    have ht : loadRate 1 1 30 (1/5) + k 8 * (1/5*30) ≤ 80 := by
      unfold loadRate
      linarith
    linarith only [ha,hb,mul_le_mul_of_nonneg_left ht (hk 1).le,
      mul_le_mul_of_nonneg_right hu' hu.le,hu]
  have hc : 1 ≤ k 2 := by
    change 1 ≤ (34/5+50*u^2)/(2/5-2*u^2)
    rw [le_div_iff₀ hz]
    nlinarith
  have hd : k 3 ≤ k 4 := by change 1 ≤ 32+250*u^2; nlinarith
  have hα : 2 ≤ Sensor.ratio k := by
    have hl : 4*k 1 ≤ k 2 := by nlinarith
    apply (le_div_iff₀ (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))).mpr
    linarith only [mul_le_mul_of_nonneg_right hl (hk 4).le,
      mul_le_mul_of_nonneg_left hd (hk 1).le]
  let ν := ceiling (k 2) (k 3) (k 4) (k 7)
  have hv : 0 ≤ ν := (div_pos (mul_pos (mul_pos (hk 2) (hk 4)) (hk 7))
    (add_pos (mul_pos (add_pos (add_pos (hk 2) (hk 3)) (hk 4)) (hk 7))
      (mul_pos (hk 2) (hk 4)))).le
  have bad (d H : ℝ) (h : 0 ≤ d) (hh : 6 ≤ H) :
      ¬ ((d + H * ((k 10 + d) / (k 9 + k 10))) / k 0 +
        max 0 ((k 10 + d) / (k 9 + k 10) - 1) ≤ 6/5) := by
    intro he
    have ht := (div_le_iff₀ (hk 0)).mp ((le_add_of_nonneg_right (le_max_left _ _)).trans he)
    have hw : 1/2 ≤ (k 10 + d) / (k 9 + k 10) := by
      change 1/2 ≤ (50+d)/(10+50)
      linarith
    linarith only [ha,hu',ht,h,mul_le_mul hh hw (by norm_num) (by linarith)]
  rintro (he|(⟨he,_⟩|he)|he)
  · linarith only [he,hα,one_div_pos.mpr (add_pos (hk 9) (hk 10))]
  · linarith
  · exact bad ν (k 8 * (3/10*30)) hv (by linarith) he
  · exact bad (loadRate 1 1 30 (1/5)) (k 8 * (1/5*30)) (by norm_num [loadRate])
      (by linarith) he

end LeanTheory.CRN.Design.Critical.Filters
