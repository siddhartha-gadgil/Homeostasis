/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZEnergyFamily

/-! # Piecewise linear control of the centered rows -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy.Center.Facet

open Phase Sensor Set Real Energy


variable {k : Fin 11 → ℝ} {m E R θ ρ U B : ℝ} {x y : State}

structure Regime (k : Fin 11 → ℝ) (E θ ρ : ℝ) (y : State) : Prop where
  low : 0 ≤ θ
  high : θ ≤ 0.2
  pos : 0 < ρ
  matchRate : ρ * (k 9 + k 10) = k 8 * Growth.Y k
  out : y 6 = θ * Growth.Y k
  small : 12 * k 8 * y 6 ≤ k 9 + k 10
  pool : 8 * E ≤ y 6
  odds : 2 ≤ ratio k

theorem Regime.below (c : Regime k E θ ρ y) : θ < 1 := by linarith only [c.high]

/-- Recover the output directly from the physical complex and the centered rows.
There is no division by the catalytic share. -/
theorem physical (hk : ∀ i, 0 < k i) (c : Regime k E θ ρ y)
    (d : State) (h : ∀ i, |row k θ d i| ≤ B) (hh : 2 * |d 7| ≤ B) :
    |d 6| ≤ 2 * B ∧ |d 0 + d 7| ≤ 1.25 * B := by
  have h₁ : (1 - θ) * (d 6 + (1 - β k) * d 7) =
      row k θ d 0 - θ * row k θ d 2 := by
    norm_num [row,lift,D,Cut.total,H]
    ring
  have h₂ : (1 - θ) * ratio k * (d 0 + d 7) = row k θ d 1 - row k θ d 2 := by
    norm_num [row,lift,D,Cut.total,H,A]
    ring
  have ht := sub_pos.mpr c.below
  have hb : β k ≤ 1 := (div_le_one (add_pos (hk 9) (hk 10))).mpr
    (le_add_of_nonneg_left (hk 9).le)
  have hB := (abs_nonneg _).trans (h 2)
  constructor
  · have hu := abs_sub (row k θ d 0) (θ * row k θ d 2)
    rw [← h₁,abs_mul,abs_of_pos ht,abs_mul,abs_of_nonneg c.low] at hu
    have hv : |d 6 + (1 - β k) * d 7| ≤ 1.5 * B := by
      linarith only [hu,h 0,hB,mul_le_mul_of_nonneg_left (h 2) c.low,
        mul_le_mul_of_nonneg_right c.high hB,
        mul_le_mul_of_nonneg_right c.high (abs_nonneg (d 6 + (1 - β k) * d 7))]
    have hw := abs_sub (d 6 + (1 - β k) * d 7) ((1 - β k) * d 7)
    rw [add_sub_cancel_right,abs_mul,abs_of_nonneg (sub_nonneg.mpr hb)] at hw
    linarith only [hw,hv,hh,mul_nonneg (coeff hk).2.2.1.le (abs_nonneg (d 7))]
  have hu := abs_sub (row k θ d 1) (row k θ d 2)
  rw [← h₂,abs_mul,abs_of_pos (mul_pos ht (coeff hk).1)] at hu
  have hv : 1.6 ≤ (1 - θ) * ratio k := by
    linarith only [mul_le_mul_of_nonneg_left c.odds ht.le,c.high]
  linarith only [hu,h 1,h 2,mul_le_mul_of_nonneg_right hv (abs_nonneg (d 0 + d 7))]

theorem field_bound (hk : ∀ i, 0 < k i) {g v s : ℝ}
    (hg : 0 ≤ g) (hv : 0 ≤ v) (ht : 0 ≤ θ) (ht' : θ ≤ 1)
    (X : Rows) (i : Row) (hs : |s| = 1) (hu : s * X i = U)
    (h : ∀ j, |X j| ≤ U) :
    s * field k θ g v X i ≤ k 8 * Growth.Y k * max 0 (|X 4| - θ * U) := by
  have le (j : Row) : s * X j ≤ U := by
    apply (le_abs_self _).trans
    rw [abs_mul,hs,one_mul]
    exact h j
  have hp := mul_pos (hk 8) (Growth.Y_pos hk)
  have hn := mul_nonneg hp.le (le_max_left 0 (|X 4| - θ * U))
  have hd (j : Row) (a : ℝ) (ha : 0 ≤ a) :=
    mul_le_mul_of_nonneg_left (le j) ha
  have he : s * X 4 ≤ |X 4| := (le_abs_self _).trans_eq (by rw [abs_mul,hs,one_mul])
  have ha := (coeff hk).1
  have hτ := (coeff hk).2.1
  have hd' {j : Row} (hji : s * X j = U) (a : ℝ) (_ha : 0 ≤ a) := congrArg (fun t => a * t) hji
  fin_cases i <;> norm_num [field] at hu ⊢
  · linarith only [hn,hd 5 _ (hk 7).le,hd' hu _ (hk 7).le]
  · linarith only [hn,hd 2 _ (hk 1).le,hd' hu _ (hk 1).le,
      hd 3 _ (mul_pos (hk 2) hτ).le,hd' hu _ (mul_pos (hk 2) hτ).le,
      hd 0 _ (mul_pos (hk 1) ha).le,hd' hu _ (mul_pos (hk 1) ha).le]
  · have h₁ := mul_le_mul_of_nonneg_left (le_max_right 0 (|X 4| - θ * U)) hp.le
    linarith only [h₁,hd 1 _ (hk 0).le,hd' hu _ (hk 0).le,mul_le_mul_of_nonneg_left he hp.le,
      hd' hu _ (mul_nonneg hp.le ht)]
  · linarith only [hn,hd 1 _ (add_pos (hk 3) (hk 4)).le,hd' hu _ (add_pos (hk 3) (hk 4)).le]
  · have hK := add_pos (hk 9) (hk 10)
    linarith only [hn,hd 2 _ (mul_nonneg hK.le ht),hd' hu _ hK.le,
      mul_le_mul_of_nonneg_left ht' (mul_nonneg hK.le ((abs_nonneg _).trans (h 2)))]
  linarith only [hn,hd 3 _ hg,hd' hu _ hg,hd 4 _ hv,hd' hu _ hv,hd 0 _ (hk 6).le,hd' hu _ (hk 6).le]

theorem support_sign (s u : ℝ) (hs : |s| = 1) : s * u ≤ |u| :=
  (le_abs_self _).trans_eq (by rw [abs_mul,hs,one_mul])

theorem choose_sign (u : ℝ) : ∃ s : ℝ, |s| = 1 ∧ s * u = |u| := by
  rcases le_total 0 u with h|h
  · exact ⟨1,by norm_num,by rw [one_mul,abs_of_nonneg h]⟩
  exact ⟨-1,by norm_num,by rw [neg_one_mul,abs_of_nonpos h]⟩

/-- At a maximum controlled by the physical complex, dissociation absorbs
the variation of both binding partners. -/
theorem complex (hk : ∀ i, 0 < k i) (c : Regime k E θ ρ y)
    (hy : Growth.PositiveSteady k m E R y) (hx : 0 ≤ x) (ht : envzCons x = ![E, R])
    {s : ℝ} (hs : |s| = 1) (h : ∀ i, |row k θ (x - y) i| ≤ B)
    (hh : 2 * |(x - y) 7| = B) (he : 2 * (s * (x - y) 7) = B) :
    2 * (s * velocity k m E R x 7) ≤ -m * B := by
  have hp : 0 ≤ B := (abs_nonneg _).trans (h 0)
  have hv : ∀ i, 0 ≤ x i := hx
  have ht₀ : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun ht 0
  have hl : 8 * x 0 ≤ y 6 := by
    linarith only [c.pool,ht₀,hv 1,hv 2,hv 3,hv 5,hv 7]
  obtain ⟨hy',ha⟩ := physical hk c (x - y) h hh.le
  have hu := (support_sign s _ hs).trans hy'
  have hw := (support_sign s _ hs).trans ha
  have h₇ := hy.2 7
  norm_num [velocity,envz_field] at h₇ ⊢
  simp only [Pi.sub_apply] at hu hw he
  have h₁ : s * (x 0 - y 0) ≤ 1.25 * B := by linarith only [hw,he,hp]
  have h₂ : k 8 * (s * (x 0 * x 6 - y 0 * y 6)) ≤ 1.5 * k 8 * y 6 * B := by
    linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg (hk 8).le (hv 0)),
      mul_le_mul_of_nonneg_left h₁ (mul_pos (hk 8) (hy.1 6)).le,
      mul_le_mul_of_nonneg_right hl (mul_nonneg (hk 8).le hp)]
  linarith only [h₂,congrArg (fun t => s * t) h₇,
    congrArg (fun t => (k 9 + k 10 + m) * t) he,mul_le_mul_of_nonneg_right c.small hp,
    mul_nonneg (mul_pos (hk 8) (hy.1 6)).le hp]

end LeanTheory.CRN.Design.Critical.Copy.Center.Facet
