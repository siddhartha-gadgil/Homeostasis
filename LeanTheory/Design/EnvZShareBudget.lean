/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZJointGlobal

/-! # A joint bound for turnover, transfer feedback and potential width -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Damping

open Phase Sensor

/-- The unused part of the competition bound pays for the transfer share. -/
theorem allocation {q : Chain} {O : ℝ} (l : Potential q O) (ho : 0 ≤ O)
    (ha : competition q ≤ 2) :
    let ν := ceiling q.C q.D q.F q.J
    let w := 1 + l.p - l.rate / q.J
    l.p - l.c ≤ w ∧ l.a + 2 * l.rate / ν + 2 * w ≤ 2 := by
  intro ν w
  have hB := q.hB
  have hC := q.hC
  have hD := q.hD
  have hF := q.hF
  have hJ := q.hJ
  have hpc := (l.bounds ho).2.2.2.1
  have h₀ := (l.bounds ho).1
  have hw : q.J * w = (q.J + q.I) * (l.p-l.c) := by
    unfold w
    rw [mul_sub,mul_div_cancel₀ _ hJ.ne']
    linarith only [l.exit]
  constructor
  · apply le_of_mul_le_mul_left _ hJ
    linarith only [hw,mul_nonneg q.hI.le (sub_nonneg.mpr hpc)]
  have hα := (div_le_iff₀ (mul_pos hB (add_pos hD hF))).mp ha
  have h : q.C*q.F*(l.a+2*l.p) + 2*(q.C+q.D+q.F)*l.rate ≤ 0 := by
    linarith only [mul_le_mul_of_nonneg_right hα h₀,l.atp,
      congrArg (fun z => (q.D+q.F)*z) l.free,congrArg (fun z => q.C*z) l.atp]
  have he : l.rate / ν = l.rate / q.J + (q.C+q.D+q.F)*l.rate / (q.C*q.F) := by
    unfold ν ceiling
    field_simp
    ring
  rw [mul_div_assoc,he]
  unfold w
  have h' : (q.C+q.D+q.F)*l.rate / (q.C*q.F) ≤ -(l.a+2*l.p)/2 := by
    rw [div_le_div_iff₀ (mul_pos hC hF) (by norm_num : (0:ℝ)<2)]
    linarith only [h]
  linarith only [h']

/-- Convert a joint width bound into a transfer share bound. -/
theorem share_of_width (k : Fin 11 → ℝ) (m E R : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hx : Growth.PositiveSteady k m E R x) (l : Potential (freeze k x hk hx.1) (k 10))
    (h : l.a + l.extra + 2 * (1 + l.p - l.rate / k 7) ≤ 2)
    (hr : x 5 + x 6 + x 7 ≤ 2 * (1 / 4) * x 4) :
    l.a + l.extra ≤ 2 ∧ l.rate * x 3 / x 4 ≤ 1/4 * (2 - (l.a + l.extra)) *
      (m + k 8 * ((k 10 + l.rate) / (k 9 + k 10)) * x 0) := by
  let w := 1 + l.p - l.rate / k 7
  have hgap : w ≤ (2 - (l.a+l.extra))/2 := by unfold w; linarith only [h]
  have hg := l.transfer
  have hj := l.exit
  simp only [freeze] at hg hj
  have hw' : k 7 * w = (k 7 + k 6) * (l.p-l.c) := by
    unfold w
    rw [mul_sub,mul_div_cancel₀ _ (hk 7).ne']
    linarith only [hj]
  have hpc : l.p - l.c ≤ w := by
    apply le_of_mul_le_mul_left _ (hk 7)
    linarith only [hw',mul_nonneg (hk 6).le (sub_nonneg.mpr (l.bounds (hk 10).le).2.2.2.1)]
  have hw := (sub_nonneg.mpr (l.bounds (hk 10).le).2.2.2.1).trans hpc
  refine ⟨by linarith only [hw,hgap],?_⟩
  have h₅ := hx.2 5
  have h₆ := hx.2 6
  have h₇ := hx.2 7
  norm_num [envz_field] at h₅ h₆ h₇
  have htr : l.rate * x 3 ≤ w * ((k 7 + m) * x 5) := by
    linarith only [congrArg (fun z => z * (l.p-l.c)) h₅,
      congrArg (fun z => z * x 3) hg,congrArg (fun z => z * x 5) hw',
      mul_le_mul_of_nonneg_right hpc (mul_nonneg hm (hx.1 5).le)]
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
  have hflux : (k 7 + m) * x 5 ≤ (m + u) * (2*(1/4)*x 4) := by
    linarith only [h₆,h₇,hrem,mul_le_mul_of_nonneg_left hr (add_nonneg hm hu.le),
      mul_nonneg hu.le (hx.1 5).le,mul_nonneg hu.le (hx.1 7).le]
  apply (div_le_iff₀ (hx.1 4)).mpr
  have hs := mul_le_mul hgap hflux (mul_nonneg (add_nonneg (hk 7).le hm) (hx.1 5).le)
    (hw.trans hgap)
  change l.rate * x 3 ≤ 1/4 * (2 - (l.a+l.extra)) * (m+u) * x 4
  linarith only [htr,hs]

/-- A comparison of the turnover ceiling with removal-complex kinetics. -/
theorem budget (k : Fin 11 → ℝ) (m E R : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hx : Growth.PositiveSteady k m E R x) (l : Potential (freeze k x hk hx.1) (k 10))
    (ha : Sensor.ratio k ≤ 2)
    (hν : ceiling (k 2) (k 3) (k 4) (k 7) ≤ k 9 + 2 * (k 9 + k 10))
    (hr : x 5 + x 6 + x 7 ≤ 2 * (1 / 4) * x 4) :
    l.a + l.extra ≤ 2 ∧ l.rate * x 3 / x 4 ≤ 1/4 * (2 - (l.a + l.extra)) *
      (m + k 8 * ((k 10 + l.rate) / (k 9 + k 10)) * x 0) := by
  let ν := ceiling (k 2) (k 3) (k 4) (k 7)
  let w := 1 + l.p - l.rate / k 7
  obtain ⟨_,hb⟩ := allocation l (hk 10).le ha
  change l.a + 2 * l.rate / ν + 2 * w ≤ 2 at hb
  obtain ⟨hv,hrate,_⟩ := branch_budget l (hk 10).le
  change 0 < ν at hv
  change l.rate ≤ ν at hrate
  have hex : l.extra ≤ 2 * l.rate / ν := by
    apply max_le (div_nonneg (mul_nonneg (by norm_num) l.nonneg) hv.le)
    change (k 10 + l.rate) / (k 9 + k 10) - 1 ≤ _
    rw [sub_le_iff_le_add,div_le_iff₀ (add_pos (hk 9) (hk 10))]
    apply le_of_mul_le_mul_right _ hv
    have e := div_mul_cancel₀ (2*l.rate) hv.ne'
    linarith only [mul_le_mul_of_nonneg_left hν l.nonneg,
      mul_le_mul_of_nonneg_left hrate (hk 9).le,congrArg (fun z => z * (k 9 + k 10)) e]
  apply share_of_width k m E R x hk hm hx l _ hr
  change l.a + l.extra + 2*w ≤ 2
  linarith only [hex,hb]

end LeanTheory.CRN.Design.Critical.Damping
