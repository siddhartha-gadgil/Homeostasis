/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZSensorDisk

/-! # Return coefficients for the six sensor states

Eliminate a reversible branch one edge at a time. The two directed
returns use the same three-stage sector estimate.
-/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

/-- Positive frozen transition rates. H and g include the free substrate. -/
structure Chain where
  A : ℝ
  B : ℝ
  C : ℝ
  D : ℝ
  F : ℝ
  g : ℝ
  I : ℝ
  J : ℝ
  H : ℝ
  K : ℝ
  hA : 0 < A
  hB : 0 < B
  hC : 0 < C
  hD : 0 < D
  hF : 0 < F
  hg : 0 < g
  hI : 0 < I
  hJ : 0 < J
  hH : 0 < H
  hK : 0 < K

/-- Eliminate a reversible excursion of rate c with return coefficient x. -/
theorem eliminate {s x : ℂ} {b c : ℝ} (hr : 0 ≤ s.re) (hi : 0 ≤ s.im)
    (hb : 0 < b) (hc : 0 ≤ c) (hx : Disk x) :
    ∃ y : ℂ, Disk y ∧ (s + b + c) * y = b + c * x * y := by
  let z := s + c * (1 - x)
  have hz : 0 ≤ z.re := by
    simp only [z,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.sub_re,Complex.one_re,zero_mul,sub_zero]
    exact add_nonneg hr (mul_nonneg hc (sub_nonneg.mpr ((Complex.re_le_norm _).trans hx.bound)))
  have ht : 0 ≤ z.im := by
    simp only [z,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.sub_im,Complex.one_im,zero_mul,add_zero]
    exact add_nonneg hi (mul_nonneg hc (sub_nonneg.mpr hx.2))
  have hn : (b : ℂ) + z ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at hh
    linarith
  refine ⟨_, passage hb hz ht, ?_⟩
  have he := div_mul_cancel₀ (b : ℂ) hn
  unfold z at *
  linear_combination he

/-- A direct exit in competition with a two-edge route back to the target. -/
theorem branch {s x y : ℂ} {b c : ℝ} (hr : 0 ≤ s.re) (hi : 0 ≤ s.im)
    (hb : 0 < b) (hc : 0 < c) (hx : Disk x) (hy : Disk y) :
    ∃ z : ℂ, Sector (1 - z) ∧ (s + b + c) * z = b + c * x * y := by
  let a := b + c
  have ha : 0 < a := add_pos hb hc
  let t : ℂ := a / ((a : ℂ) + s)
  have ht : Disk t := passage ha hr hi
  have hn : (a : ℂ) + s ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at hh
    linarith
  have h₁ : Sector (1 - t) := by
    simpa using triple_sector ht (show Disk 1 by norm_num [Disk]) (show Disk 1 by norm_num [Disk])
  have h₂ := triple_sector ht hx hy
  let z := ((b : ℂ) * t + c * (t * x * y)) / a
  refine ⟨z, ?_, ?_⟩
  · have hz : 1 - z = ((b : ℂ) * (1 - t) + c * (1 - t * x * y)) / a := by
      unfold z
      rw [eq_div_iff (Complex.ofReal_ne_zero.mpr ha.ne'), sub_mul,
        div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr ha.ne')]
      unfold a
      push_cast
      ring
    rw [hz]
    simp only [Sector,Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.add_re,
      Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,add_zero] at h₁ h₂ ⊢
    constructor
    · exact div_nonneg (add_nonneg (mul_nonneg hb.le h₁.1) (mul_nonneg hc.le h₂.1)) ha.le
    · rw [← mul_div_assoc, ← add_div]
      apply div_nonneg _ ha.le
      linarith only [mul_nonneg hb.le h₁.2,mul_nonneg hc.le h₂.2]
  · have he : t * ((a : ℂ) + s) = a := div_mul_cancel₀ _ hn
    unfold z
    rw [← mul_div_assoc, div_eq_iff (Complex.ofReal_ne_zero.mpr ha.ne')]
    unfold a at *
    push_cast at *
    linear_combination ((b : ℂ) + c * x * y) * he


/-- The same elimination when the returning branch only satisfies a sector bound. -/
theorem sector_step {s x : ℂ} {b c : ℝ} (hr : 0 ≤ s.re) (hi : 0 ≤ s.im)
    (hb : 0 < b) (hc : 0 < c) (hx : Sector (1 - x)) :
    ∃ y : ℂ, Sector (1 - y) ∧ (s + b + c) * y = b + c * x * y := by
  let z := s + c * (1 - x)
  have hz : Sector z := by
    simp only [z,Sector,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
    exact ⟨add_nonneg hr (mul_nonneg hc.le hx.1),by linarith only [hr,hi,mul_nonneg hc.le hx.2]⟩
  have hn : (b : ℂ) + z ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at hh
    linarith [hz.1]
  refine ⟨b / ((b : ℂ) + z), ?_, ?_⟩
  · rw [one_sub_div hn, add_sub_cancel_left]
    exact hz.extend hb
  · have he := div_mul_cancel₀ (b : ℂ) hn
    unfold z at *
    linear_combination he

/-- Positive scaling preserves the sector. -/
theorem Sector.scale {x : ℂ} {a : ℝ} (hx : Sector x) (ha : 0 < a) :
    Sector ((a : ℂ) * x) := by
  simp only [Sector,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,add_zero]
  exact ⟨mul_nonneg ha.le hx.1,by linarith only [mul_nonneg ha.le hx.2]⟩

/-- The six equations for a sensor response with sources only at h and p.
The sensor order is free, ADP-bound, removal complex, ATP-bound,
phosphorylated and transfer complex. -/
structure Rows (k : Chain) (s : ℂ) (v : Fin 6 → ℂ) (h p : ℂ) : Prop where
  free : (s + k.B + k.C) * v 0 = k.A * v 1 + k.D * v 3 + k.J * v 5
  adp : (s + k.A + k.H) * v 1 = k.B * v 0 + k.K * v 2
  removal : (s + k.K) * v 2 = k.H * v 1 + h
  atp : (s + k.D + k.F) * v 3 = k.C * v 0
  phospho : (s + k.g) * v 4 = k.F * v 3 + k.I * v 5 + p
  transfer : (s + k.I + k.J) * v 5 = k.g * v 4

/-- The phosphorylated-sensor diagonal reduces to a scalar sector load. -/
theorem phospho_load {k : Chain} {s p : ℂ} {v : Fin 6 → ℂ}
    (hr : 0 ≤ s.re) (hi : 0 ≤ s.im) (hv : Rows k s v 0 p) :
    ∃ z : ℂ, Sector z ∧ (s + z) * v 4 = p := by
  obtain ⟨h,hh,eh⟩ := eliminate hr hi k.hK le_rfl
    (show Disk 0 by norm_num [Disk])
  simp only [Complex.ofReal_zero,zero_mul,add_zero] at eh
  obtain ⟨a,ha,ea⟩ := eliminate hr hi k.hA k.hH.le hh
  obtain ⟨z,hz,ez⟩ := eliminate hr hi k.hC k.hB.le ha
  obtain ⟨t,ht,et⟩ := eliminate hr hi k.hF k.hD.le hz
  obtain ⟨c,hc,ec⟩ := branch hr hi k.hI k.hJ hz ht
  refine ⟨k.g * (1 - c), hc.scale k.hg, ?_⟩
  linear_combination
    z*t * hv.free + a*z*t * hv.adp + h*a*z*t * hv.removal + t * hv.atp +
    hv.phospho + c * hv.transfer - v 0*t * ez - v 1*z*t * ea -
    v 2*a*z*t * eh - v 3 * et - v 5 * ec

/-- The removal-complex diagonal reduces to a scalar sector load. -/
theorem removal_load {k : Chain} {s h : ℂ} {v : Fin 6 → ℂ}
    (hr : 0 ≤ s.re) (hi : 0 ≤ s.im) (hv : Rows k s v h 0) :
    ∃ z : ℂ, Sector z ∧ (s + z) * v 2 = h := by
  obtain ⟨p,hp,ep⟩ := eliminate hr hi k.hg le_rfl
    (show Disk 0 by norm_num [Disk])
  simp only [Complex.ofReal_zero,zero_mul,add_zero] at ep
  obtain ⟨c,hc,ec⟩ := eliminate hr hi k.hJ k.hI.le hp
  obtain ⟨t,ht,et⟩ := branch hr hi k.hD k.hF hp hc
  obtain ⟨z,hz,ez⟩ := sector_step hr hi k.hB k.hC ht
  obtain ⟨a,ha,ea⟩ := sector_step hr hi k.hH k.hA hz
  refine ⟨k.K * (1 - a), ha.scale k.hK, ?_⟩
  linear_combination
    z*a * hv.free + a * hv.adp + hv.removal + t*z*a * hv.atp +
    p*c*z*a * hv.phospho + c*z*a * hv.transfer - v 0*a * ez - v 1 * ea -
    v 3*z*a * et - v 4*c*z*a * ep - v 5*z*a * ec

end LeanTheory.CRN.Design.Sensor
