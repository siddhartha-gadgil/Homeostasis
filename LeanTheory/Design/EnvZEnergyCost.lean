/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZExitExample

/-! # A joint quadratic estimate for the largest row and removal row -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy.Center.Energy

open Phase Sensor Set Real


variable {k : Fin 11 → ℝ} {m θ ρ U V : ℝ}

/-- Interpolate the two exact square bounds at K=0 and K=4m. -/
theorem exchange {K : ℝ} (hK : 0 ≤ K) (hK' : K ≤ 4 * m)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hr : 2 * ρ * θ ≤ 1) :
    m * U * V + K * V * (ρ * θ * U - V) ≤ m / 2 * (U ^ 2 + V ^ 2) := by
  linarith only [mul_nonneg (sub_nonneg.mpr hK') (sq_nonneg (U - V)),
    mul_nonneg hK (sq_nonneg (U - 3 * V)),
    mul_le_mul_of_nonneg_left hr (mul_nonneg hK (mul_nonneg hu hv))]

/-- Bound the common forcing using the joint quadratic norm. -/
theorem signed_bound {β : ℝ} (hb : 0 < β) (hb' : β ≤ 1)
    (ht' : 10 * θ ≤ β) (hρ : 5 ≤ ρ * β)
    (hu : 0 ≤ U) (hv : 0 ≤ V) :
    (U + ρ * V) * ((β + θ) * U + (1 - β) / ρ * V) ≤
      (1 - θ) * (0.9 * ρ * β) * (U ^ 2 + V ^ 2) := by
  have hp := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hρ) hb.le
  have h₁ : β + θ ≤ 1.1 * β := by linarith
  have h₂ : 1 ≤ 0.2 * ρ := by linarith [mul_le_mul_of_nonneg_left hb' hp.le]
  have h₃ : β + θ ≤ 0.22 * ρ * β := by
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hb.le]
  have h₄ : 1 - β ≤ 0.2 * ρ * β := by linarith
  have h₅ : (1 - β) / ρ ≤ 0.04 * ρ * β := by
    rw [div_le_iff₀ hp]
    linarith only [h₂,hb,mul_le_mul_of_nonneg_right hρ hp.le]
  have h₆ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg U)
  have h₇ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hp.le (mul_nonneg hu hv))
  have h₈ := mul_le_mul_of_nonneg_left h₅ (mul_nonneg hu hv)
  have h₉ := mul_le_mul_of_nonneg_left (show 0.9 ≤ 1 - θ by linarith)
    (mul_nonneg (mul_pos hp hb).le (add_nonneg (sq_nonneg U) (sq_nonneg V)))
  rw [add_mul,mul_add (ρ * V),show ρ * V * ((1 - β) / ρ * V) = (1 - β) * V ^ 2 by field_simp]
  linarith only [mul_le_mul_of_nonneg_right h₄ (sq_nonneg V),h₆,h₇,h₈,h₉,
    mul_nonneg (mul_pos hp hb).le (sq_nonneg U),mul_nonneg (mul_pos hp hb).le (sq_nonneg V),
    mul_nonneg (mul_pos hp hb).le (sq_nonneg (U - V))]

theorem active (hk : ∀ i, 0 < k i) {g v : ℝ} (hg : 0 ≤ g) (hv : 0 ≤ v)
    (ht : 0 ≤ θ) (ht' : θ ≤ 1) (X : Rows) (i : Row) (h : ∀ j, |X j| ≤ |X i|) :
    X i * field k θ g v X i ≤ k 8 * Growth.Y k * |X i| * |X 4| := by
  have hd (j : Row) : X i * (X j - X i) ≤ 0 := by
    linarith only [sq_le_sq.mpr (h j),sq_nonneg (X i - X j)]
  have hh := mul_pos (hk 8) (Growth.Y_pos hk)
  have hp := mul_nonneg (mul_nonneg hh.le (abs_nonneg (X i))) (abs_nonneg (X 4))
  have ha := le_abs_self (X i * X 4)
  rw [abs_mul] at ha
  have h₄ := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (add_pos (hk 9) (hk 10)).le ht) (hd 2)
  have hτ := (coeff hk).2.1
  have hα := (coeff hk).1
  unfold field
  fin_cases i <;> norm_num at hd hp ha h₄ ⊢
  · linarith only [hp,mul_nonpos_of_nonneg_of_nonpos (hk 7).le (hd 5)]
  · linarith only [hp,mul_nonpos_of_nonneg_of_nonpos (hk 1).le (hd 2),
      mul_nonpos_of_nonneg_of_nonpos (mul_pos (hk 2) hτ).le (hd 3),
      mul_nonpos_of_nonneg_of_nonpos (mul_pos (hk 1) hα).le (hd 0)]
  · linarith only [mul_nonpos_of_nonneg_of_nonpos (hk 0).le (hd 1),
      mul_le_mul_of_nonneg_left ha hh.le,mul_nonneg (mul_nonneg hh.le ht) (sq_nonneg (X 2))]
  · linarith only [hp,mul_nonpos_of_nonneg_of_nonpos (add_pos (hk 3) (hk 4)).le (hd 1)]
  · linarith only [hp,h₄,mul_nonneg (mul_nonneg (add_pos (hk 9) (hk 10)).le
      (sub_nonneg.mpr ht')) (sq_nonneg (X 4))]
  linarith only [hp,mul_nonpos_of_nonneg_of_nonpos hg (hd 3),
    mul_nonpos_of_nonneg_of_nonpos hv (hd 4),mul_nonpos_of_nonneg_of_nonpos (hk 6).le (hd 0)]

structure Regime (k : Fin 11 → ℝ) (m θ ρ : ℝ) : Prop where
  low : 0 ≤ θ
  scale : 0 < ρ
  exitBound : k 9 + k 10 ≤ 4 * m
  norm : k 8 * Growth.Y k = m * ρ
  weak : 2 * ρ * θ ≤ 1
  supply : 5 ≤ ρ * β k

theorem Regime.small (c : Regime k m θ ρ) : 10 * θ ≤ β k := by
  apply le_of_mul_le_mul_left _ c.scale
  linarith only [c.supply,c.weak]

theorem Regime.below (hk : ∀ i, 0 < k i) (c : Regime k m θ ρ) : θ < 1 := by
  have hb : β k ≤ 1 := (div_le_one (add_pos (hk 9) (hk 10))).mpr
    (le_add_of_nonneg_left (hk 9).le)
  linarith only [c.small,hb]

theorem input (hk : ∀ i, 0 < k i) (c : Regime k m θ ρ)
    (d : State) (i : Row) (h : ∀ j, |row k θ d j| ≤ |row k θ d i|) :
    let X := row k θ d
    (|X i| + ρ ^ 2 * |X 4|) * |β k * d 6| ≤
      0.9 * ρ * β k * (X i ^ 2 + (ρ * X 4) ^ 2) := by
  intro X
  have hb := (coeff hk).2.2.1
  have hb' : β k ≤ 1 := (div_le_one (add_pos (hk 9) (hk 10))).mpr
    (le_add_of_nonneg_left (hk 9).le)
  have h₁ : (1 - θ) * |β k * d 6| ≤
      (β k + θ) * |X i| + (1 - β k) * |X 4| := by
    rw [← abs_of_pos (sub_pos.mpr (c.below hk)),← abs_mul,output]
    apply (abs_add_le _ _).trans
    apply (add_le_add_left (abs_sub _ _) _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos hb,abs_of_nonneg c.low,
      abs_of_nonneg (sub_nonneg.mpr hb')]
    unfold X
    linarith only [mul_le_mul_of_nonneg_left (h 0) hb.le,mul_le_mul_of_nonneg_left (h 2) c.low]
  have hp := c.scale
  have hs := signed_bound hb hb' (c.small) c.supply (abs_nonneg (X i))
    (mul_nonneg hp.le (abs_nonneg (X 4)))
  rw [show (1 - β k) / ρ * (ρ * |X 4|) = (1 - β k) * |X 4| by field_simp,
    mul_pow,sq_abs,sq_abs] at hs
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (c.below hk))
  linarith only [hs,mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ |X i| + ρ ^ 2 * |X 4| by positivity)]

theorem cost (hk : ∀ i, 0 < k i) (c : Regime k m θ ρ)
    {g v : ℝ} (hg : 0 ≤ g) (hv : 0 ≤ v)
    (X : Rows) (i : Row) (h : ∀ j, |X j| ≤ |X i|) :
    X i * field k θ g v X i + ρ ^ 2 * X 4 * field k θ g v X 4 ≤
      m / 2 * (X i ^ 2 + (ρ * X 4) ^ 2) := by
  have ha := active hk hg hv c.low (c.below hk).le X i h
  rw [c.norm] at ha
  have hK := add_pos (hk 9) (hk 10)
  have he := exchange hK.le c.exitBound (abs_nonneg (X i))
    (mul_nonneg c.scale.le (abs_nonneg (X 4))) c.weak
  rw [mul_pow,sq_abs,sq_abs] at he
  have hh := le_abs_self (X 4 * X 2)
  rw [abs_mul] at hh
  have ht := hh.trans (mul_le_mul_of_nonneg_left (h 2) (abs_nonneg _))
  norm_num [field] at ha ⊢
  have hh' : |X 4| * |X 4| = X 4 ^ 2 := by rw [← sq,sq_abs]
  have aux := congrArg (fun t => ρ ^ 2 * (k 9 + k 10) * t) hh'
  linarith only [he,ha,aux,mul_le_mul_of_nonneg_left ht
    (mul_nonneg (mul_nonneg (sq_nonneg ρ) hK.le) c.low)]

end LeanTheory.CRN.Design.Critical.Copy.Center.Energy
