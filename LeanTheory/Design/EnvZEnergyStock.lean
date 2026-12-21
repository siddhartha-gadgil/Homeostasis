/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZEnergyPeak

/-! # A linear balance controlling cumulative ADP occupancy -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy.Center.Energy

open Phase Sensor Set Real


variable {k : Fin 11 → ℝ} {m E R θ ρ : ℝ} {y x : State}

structure Weights (k : Fin 11 → ℝ) (m R : ℝ) where
  d : ℝ
  l : ℝ
  q : ℝ
  b : ℝ
  hd : 0 < d
  hl : 0 < l
  hb : 0 < b
  transfer : d * (k 5 * R + k 6 + k 7 + m) = k 7
  rate : l = m + d * k 5 * R
  atp : q * (k 3 + k 4 + m) = 1 + k 4 / l
  adp : b * k 1 = 1 + q * k 2

theorem weights (hk : ∀ i, 0 < k i) (hm : 0 < m) (hr : 0 < R) :
    Nonempty (Weights k m R) := by
  have h₁ := hk 1
  have h₂ := hk 2
  have h₄ := hk 4
  have h₅ := hk 5
  have h₇ := hk 7
  have ht := add_pos (add_pos (add_pos (mul_pos h₅ hr) (hk 6)) h₇) hm
  have hu := add_pos (add_pos (hk 3) h₄) hm
  let d := k 7 / (k 5 * R + k 6 + k 7 + m)
  let l := m + d * k 5 * R
  let q := (1 + k 4 / l) / (k 3 + k 4 + m)
  have hd : 0 < d := div_pos h₇ ht
  have hl : 0 < l := by unfold l; positivity
  have hq : 0 < q := div_pos (by positivity) hu
  exact ⟨⟨d,l,q,(1 + q * k 2) / k 1,hd,hl,by positivity,div_mul_cancel₀ _ ht.ne',
    rfl,div_mul_cancel₀ _ hu.ne',div_mul_cancel₀ _ h₁.ne'⟩⟩

namespace Weights

variable (w : Weights k m R)

def N := 1 + w.b * (k 0 + m)

def stock (x : State) :=
  (x 3 + x 5 - w.d * x 5) / w.l + w.q * x 2 - w.b * (x 0 + x 7)

theorem balance (ht : envzCons x = ![E, R]) :
    E + w.stock (velocity k m E R x) = w.N * x 0 + (1 + w.b * m) * x 7 +
      w.d * k 5 * (R - x 4) * x 3 / w.l := by
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun ht 0
  have hp : velocity k m E R x 3 + velocity k m E R x 5 - w.d * velocity k m E R x 5 =
      k 4 * x 2 - w.l * (x 3 + x 5) + w.d * k 5 * (R - x 4) * x 3 := by
    norm_num [velocity,envz_field]
    linarith only [congrArg (fun t => t * x 5) w.transfer,
      congrArg (fun t => t * (x 3 + x 5)) w.rate]
  unfold stock N
  rw [hp,add_div,sub_div,mul_div_cancel_left₀ _ w.hl.ne',← div_mul_eq_mul_div]
  norm_num [velocity,envz_field]
  linarith only [he,congrArg (fun t => t * x 2) w.atp,congrArg (fun t => t * x 1) w.adp]

theorem bound (hk : ∀ i, 0 < k i) (hm : 0 < m) (hn : 0 ≤ x)
    (ht : envzCons x = ![E, R]) :
    w.N * x 0 ≤ E + w.stock (velocity k m E R x) := by
  have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun ht 1
  have hn' : ∀ i, 0 ≤ x i := hn
  have hh : 0 ≤ R - x 4 := by linarith only [hr,hn' 5,hn' 6,hn' 7]
  rw [w.balance ht]
  exact le_trans (le_add_of_nonneg_right
    (mul_nonneg (add_pos zero_lt_one (mul_pos w.hb hm)).le (hn 7)))
    (le_add_of_nonneg_right (div_nonneg
      (mul_nonneg (mul_nonneg (mul_pos w.hd (hk 5)).le hh) (hn 3)) w.hl.le))

theorem capacity (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hr : 2 * R ≤ 3 * y 4) :
    2 * E ≤ 3 * w.N * (y 0 + y 7) := by
  have ht := equilibrium_totals hm y hy.2
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun ht 0
  have hp : y 3 ≤ E := by linarith only [he,hy.1 0,hy.1 1,hy.1 2,hy.1 5,hy.1 7]
  have h := w.balance ht
  rw [show velocity k m E R y = 0 from funext hy.2,
    show w.stock 0 = 0 by simp [stock]] at h
  have hu : 3 * (w.d * k 5 * (R - y 4) * y 3 / w.l) ≤ E := by
    rw [← mul_div_assoc,div_le_iff₀ w.hl]
    linarith only [mul_le_mul_of_nonneg_left hr (mul_pos (mul_pos w.hd (hk 5)) (hy.1 3)).le,
      congrArg (fun t => t * y 3) w.rate,mul_pos hm (hy.1 3),
      mul_le_mul_of_nonneg_right hp w.hl.le]
  unfold N at *
  linarith only [hu,h,mul_pos (mul_pos w.hb (hk 0)) (hy.1 7)]

end Weights

end LeanTheory.CRN.Design.Critical.Copy.Center.Energy
