/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-! # Algebraic phase bounds for the sensor response -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

/-- Lower half of the closed disk with diameter from zero to one. -/
def Disk (z : ℂ) : Prop := ‖z‖ ^ 2 ≤ z.re ∧ z.im ≤ 0

/-- The sector from slope −1/7 to the positive imaginary axis. -/
def Sector (z : ℂ) : Prop := 0 ≤ z.re ∧ 0 ≤ z.re + 7 * z.im

theorem Disk.nonneg {z : ℂ} (h : Disk z) : 0 ≤ z.re := (sq_nonneg _).trans h.1

theorem Disk.bound {z : ℂ} (h : Disk z) : ‖z‖ ≤ 1 := by
  nlinarith [h.1, Complex.re_le_norm z]

/-- Two disk factors satisfy a sharper cardioid bound. -/
theorem pair_bound {x y : ℂ} (hx : Disk x) (hy : Disk y) :
    2 * ‖x * y‖ ^ 2 ≤ ‖x * y‖ + (x * y).re := by
  have h := Complex.re_le_norm (x * star y)
  simp only [norm_mul, Complex.norm_conj, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im] at h
  rw [norm_mul, mul_pow, Complex.mul_re]
  linarith only [h, mul_le_mul hx.1 hy.1 (sq_nonneg _) hx.nonneg]

/-- Crossing into the upper half-plane forces the first product far
enough to the left. -/
theorem crossing {w z : ℂ} (hw : w.im ≤ 0) (hz : Disk z) (hp : 0 < (w * z).im) :
    ‖w‖ * ‖z‖ ≤ -w.re := by
  rw [Complex.mul_im] at hp
  have hr : w.re < 0 := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos h hz.2,
      mul_nonpos_of_nonpos_of_nonneg hw hz.nonneg]
  have h : (w.im * z.re) ^ 2 ≤ (w.re * z.im) ^ 2 := by
    have hn := mul_nonpos_of_nonpos_of_nonneg hw hz.nonneg
    rw [← neg_sq]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hs : (‖w‖ * z.re) ^ 2 ≤ (-w.re * ‖z‖) ^ 2 := by
    rw [mul_pow,mul_pow,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,
      Complex.normSq_apply]
    linarith only [h]
  have ht := le_of_sq_le_sq hs (mul_nonneg (neg_nonneg.mpr hr.le) (norm_nonneg _))
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (show z ≠ 0 by
    rintro rfl
    simp at hp))
  rw [mul_assoc, ← sq]
  exact (mul_le_mul_of_nonneg_left hz.1 (norm_nonneg _)).trans ht


/-- A triple product which turns upward has modulus at most one eighth.
The proof uses only the disk inequalities and real polynomial arithmetic. -/
theorem triple_bound {x y z : ℂ} (hx : Disk x) (hy : Disk y) (hz : Disk z)
    (hp : 0 < (x * y * z).im) : ‖x * y * z‖ ≤ 1 / 8 := by
  have hw : (x * y).im ≤ 0 := by
    rw [Complex.mul_im]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hx.nonneg hy.2)
      (mul_nonpos_of_nonpos_of_nonneg hx.2 hy.nonneg)
  have hc := crossing hw hz hp
  have hxy : 0 < ‖x * y‖ := norm_pos_iff.mpr (by
    intro h
    simp [h] at hp)
  have h : 2 * ‖x * y‖ ≤ 1 - ‖z‖ := by
    apply le_of_mul_le_mul_left _ hxy
    linarith only [pair_bound hx hy,hc]
  rw [norm_mul]
  linarith only [mul_le_mul_of_nonneg_right h (norm_nonneg z),sq_nonneg (‖z‖ - 1 / 2)]

/-- The return defect of a three-stage passage belongs to the sensor sector. -/
theorem triple_sector {x y z : ℂ} (hx : Disk x) (hy : Disk y) (hz : Disk z) :
    Sector (1 - x * y * z) := by
  have hn : ‖x * y * z‖ ≤ 1 := by
    rw [norm_mul,norm_mul]
    have hxy := (mul_le_mul_of_nonneg_right hx.bound (norm_nonneg y)).trans
      (show 1 * ‖y‖ ≤ 1 by simpa using hy.bound)
    simpa using mul_le_mul hxy hz.bound (norm_nonneg z) zero_le_one
  have h := (Complex.re_le_norm _).trans hn
  simp only [Sector,Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im]
  refine ⟨by linarith,?_⟩
  by_cases hp : 0 < (x * y * z).im
  · have hb := triple_bound hx hy hz hp
    linarith only [(Complex.re_le_norm _).trans hb, (Complex.im_le_norm _).trans hb]
  · linarith

/-- Both components obey the sharp sector gain in squared form. -/
theorem sector_squares {s z : ℂ} (hs : 0 ≤ s.re) (hi : 0 ≤ s.im) (hz : Sector z) :
    49 * ‖s‖ ^ 2 ≤ 50 * ‖s + z‖ ^ 2 ∧ 49 * ‖z‖ ^ 2 ≤ 50 * ‖s + z‖ ^ 2 := by
  have hr := mul_nonneg hs hz.1
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
  rcases le_total 0 z.im with h | h
  · constructor <;> linarith only [hr, mul_nonneg hi h,sq_nonneg s.re,sq_nonneg s.im,
      sq_nonneg z.re,sq_nonneg z.im]
  have he := mul_nonneg hz.2 (show 0 ≤ z.re - 7 * z.im by linarith [hz.1])
  constructor
  · linarith only [hr,he,sq_nonneg s.re,sq_nonneg (s.im + 50 * z.im)]
  · linarith only [hr,he,sq_nonneg s.re,sq_nonneg (s.im + z.im)]

/-- The uniform sensor gain used in the abundance and phosphorylation test. -/
theorem sector_gain {s z : ℂ} (hs : 0 ≤ s.re) (hi : 0 ≤ s.im) (hz : Sector z) :
    ‖s‖ ≤ (1011 / 1000 : ℝ) * ‖s + z‖ ∧ ‖z‖ ≤ (1011 / 1000 : ℝ) * ‖s + z‖ := by
  obtain ⟨h₁,h₂⟩ := sector_squares hs hi hz
  constructor <;> apply le_of_sq_le_sq _ (by positivity) <;>
    linarith only [h₁,h₂,sq_nonneg ‖s + z‖]

/-- A single passage with positive rate and a first-quadrant load stays
in the lower half disk. -/
theorem passage {z : ℂ} {b : ℝ} (hb : 0 < b) (hr : 0 ≤ z.re) (hi : 0 ≤ z.im) :
    Disk (b / ((b : ℂ) + z)) := by
  have hn : 0 < Complex.normSq ((b : ℂ) + z) := by
    rw [Complex.normSq_apply,Complex.add_re,Complex.ofReal_re]
    nlinarith [sq_pos_of_pos (add_pos_of_pos_of_nonneg hb hr), sq_nonneg ((b : ℂ) + z).im]
  constructor
  · rw [Complex.sq_norm,Complex.normSq_div,Complex.div_re, ← add_div]
    apply div_le_div_of_nonneg_right _ hn.le
    simp only [Complex.normSq_apply,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re]
    linarith only [mul_nonneg hb.le hr]
  · rw [Complex.div_im, ← sub_div]
    apply div_nonpos_of_nonpos_of_nonneg _ hn.le
    simp only [Complex.ofReal_im, Complex.ofReal_re, Complex.add_im, zero_add, zero_mul]
    exact sub_nonpos.mpr (mul_nonneg hb.le hi)

/-- Passing through another reversible edge preserves the sector. -/
theorem Sector.extend {z : ℂ} {b : ℝ} (hz : Sector z) (hb : 0 < b) :
    Sector (z / ((b : ℂ) + z)) := by
  have hn := Complex.normSq_nonneg ((b : ℂ) + z)
  simp only [Sector, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_add, ← add_div, ← sub_div]
  constructor
  · apply div_nonneg _ hn
    exact add_nonneg (mul_nonneg hz.1 (add_nonneg hb.le hz.1)) (mul_self_nonneg _)
  · rw [← mul_div_assoc, ← add_div]
    apply div_nonneg _ hn
    linarith only [mul_nonneg hb.le hz.2,sq_nonneg z.re,sq_nonneg z.im]

end LeanTheory.CRN.Design.Sensor
