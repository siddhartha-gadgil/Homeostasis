/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZSectorMeasured
public import LeanTheory.Design.EnvZJointEnergy

/-! # Transfer feedback from the loss of productive competition -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Damping

open Phase Sensor

/-- The transfer contribution is controlled by the gap in the competition bound. -/
theorem transfer (k : Fin 11 → ℝ) (m E R : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hx : Growth.PositiveSteady k m E R x) (l : Potential (freeze k x hk hx.1) (k 10))
    (ha : Sensor.ratio k ≤ 2) (b : ℝ)
    (hr : x 5 + x 6 + x 7 ≤ 2 * b * x 4) :
    l.rate * x 3 / x 4 ≤ b * (2 - l.a) *
      (m + k 8 * ((k 10 + l.rate) / (k 9 + k 10)) * x 0) := by
  obtain ⟨_,_,hc,hcp,hp,_⟩ := l.bounds (hk 10).le
  have hf := l.free
  have ht := l.atp
  have hg := l.transfer
  have hj := l.exit
  simp only [freeze] at hf ht hg hj
  have hgap : l.a ≤ -2*l.p := by
    have h := (div_le_iff₀ (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))).mp ha
    apply le_of_mul_le_mul_left _ (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
    linarith only [mul_le_mul_of_nonneg_right h (neg_nonneg.mpr hp),
      congrArg (fun z => z * (k 3 + k 4)) hf,congrArg (fun z => k 2 * z) ht,
      mul_nonneg (add_pos (hk 3) (hk 4)).le l.nonneg, mul_nonneg (hk 2).le l.nonneg]
  have h₅ := hx.2 5
  have h₆ := hx.2 6
  have h₇ := hx.2 7
  norm_num [envz_field] at h₅ h₆ h₇
  have htr : l.rate * x 3 ≤ (1 + l.p) * ((k 7 + m) * x 5) := by
    linarith only [congrArg (fun z => z * (l.p-l.c)) h₅,
      congrArg (fun z => z * x 3) hg,congrArg (fun z => z * x 5) hj,
      mul_nonneg l.nonneg (hx.1 5).le,
      mul_nonneg (mul_nonneg hm (hx.1 5).le) (show 0 ≤ 1+l.c by linarith only [hc])]
  let u := k 8 * ((k 10 + l.rate) / (k 9 + k 10)) * x 0
  have hu : 0 < u := mul_pos (mul_pos (hk 8) (div_pos
    (add_pos_of_pos_of_nonneg (hk 10) l.nonneg) (add_pos (hk 9) (hk 10)))) (hx.1 0)
  have hrem : k 10 * x 7 ≤ u * x 6 := by
    unfold u
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply (le_div_iff₀ (add_pos (hk 9) (hk 10))).mpr
    linarith only [congrArg (fun z => z * k 10) h₇,
      mul_nonneg (mul_nonneg hm (hx.1 7).le) (hk 10).le,
      mul_nonneg (mul_nonneg (mul_nonneg (hk 8).le l.nonneg) (hx.1 0).le) (hx.1 6).le]
  have hflux : (k 7 + m) * x 5 ≤ (m + u) * (2*b*x 4) := by
    linarith only [h₆,h₇,hrem,mul_le_mul_of_nonneg_left hr (add_nonneg hm hu.le),
      mul_nonneg hu.le (hx.1 5).le,mul_nonneg hu.le (hx.1 7).le]
  apply (div_le_iff₀ (hx.1 4)).mpr
  have hs := mul_le_mul (show 1+l.p ≤ (2-l.a)/2 by linarith only [hgap]) hflux
    (mul_nonneg (add_nonneg (hk 7).le hm) (hx.1 5).le)
    (by linarith only [hgap,hc,hcp])
  change l.rate * x 3 ≤ b * (2 - l.a) * (m + u) * x 4
  linarith only [htr,hs]

end LeanTheory.CRN.Design.Critical.Damping
