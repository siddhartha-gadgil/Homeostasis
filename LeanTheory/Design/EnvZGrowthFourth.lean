/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZGrowthThird

/-! # Reducing the growth stability test to the fifth Hurwitz minor -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Growth.Jacobian

/-- Two adjacent determinant identities exclude a nonpositive fourth
minor when the fifth is positive and the first Routh row has this sign. -/
theorem fourth_of_fifth {a b c d e f : ℝ}
    (ha : 0 < a) (hf : 0 < f) (hd : e ≤ a * d)
    (hu : 0 < hurwitz6Δ₂ a b c) (hv : 0 < hurwitz6Δ₃ a b c d e)
    (ht : 0 < hurwitz6Δ₅ a b c d e f) :
    0 < hurwitz6Δ₄ a b c d e f := by
  let u := hurwitz6Δ₂ a b c
  let v := hurwitz6Δ₃ a b c d e
  let w := hurwitz6Δ₄ a b c d e f
  let t := hurwitz6Δ₅ a b c d e f
  let g := e*u-a^2*f
  have h₁ : a*w+u*g = (a*d-e)*v := by
    unfold w g u v hurwitz6Δ₂ hurwitz6Δ₃ hurwitz6Δ₄
    ring
  have h₂ : u*t+f*v^2 = w*g := by
    unfold t w g u v hurwitz6Δ₂ hurwitz6Δ₃ hurwitz6Δ₄ hurwitz6Δ₅
    ring
  by_contra! hw
  have hg : 0 ≤ g := by
    apply nonneg_of_mul_nonneg_right _ hu
    change 0 ≤ u*g
    linarith only [h₁,mul_nonneg (sub_nonneg.mpr hd) hv.le,
      mul_nonpos_of_nonneg_of_nonpos ha.le hw]
  exact (mul_nonpos_of_nonpos_of_nonneg hw hg).not_gt
    (h₂ ▸ add_pos (mul_pos hu ht) (mul_pos hf (pow_pos hv 2)) : 0 < w*g)

/-- Group the two transfer contributions under the common term z²r. -/
private theorem grouped_gap {z p b e j h r s w q l o n x : ℝ}
    (hz : 0 < z) (hp : 0 < p) (hb : 0 < b) (he : 0 < e)
    (hj : 0 < j) (hh : 0 < h) (hr : 0 < r) (hw : 0 < w)
    (hq : 0 < q) (hl : 0 < l) (ho : 0 < o) (hn : 0 < n)
    (hb' : b ≤ p) (hs : s ≤ r) (hx : x ≤ b * e) (hj' : j + h ≤ z ^ 2) :
    z*w+h*r+j*s+o*(x+e*z+b*j)-n ≤
    (z+p)*(w+z*r+h*q+j*l+o*(e+b*z+j)) := by
  have ht : x+e*z+b*j ≤ (z+p)*(e+b*z+j) := by
    linarith only [hx,mul_le_mul_of_nonneg_right hb' he.le,
      mul_le_mul_of_nonneg_right hb' hj.le,show 0 < z*j+b*z^2+p*b*z by positivity]
  linarith only [mul_le_mul_of_nonneg_left hs hj.le,
    mul_le_mul_of_nonneg_right hj' hr.le,mul_le_mul_of_nonneg_left ht ho.le,hn,
    show 0 < p*w+p*z*r+(z+p)*(h*q+j*l) by positivity]

/-- The comparison holds before growth translation without a balance hypothesis. -/
theorem raw_gap {A B C D F G H I J L M N O : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hF : 0 < F)
    (hG : 0 < G) (hH : 0 < H) (hI : 0 < I) (hJ : 0 < J)
    (hL : 0 < L) (hM : 0 < M) (hN : 0 < N) (hO : 0 < O) :
    let a := raw A B C D F G H I J L M N O
    a 5 ≤ a 1 * a 4 := by
  intro a
  have hz : J*G+H*J ≤ (G+H+I+J)^2 := by
    linarith only [sq_nonneg (G+H+I-J),show 0 < 3*J*(G+H)+4*I*J by positivity]
  simp only [a,raw,Fin.isValue,Matrix.cons_val]
  rw [mul_assoc (B+C+D+F+A) J G]
  apply grouped_gap <;> try positivity
  · linarith only [hN,hO,hM,hL]
  · linarith only [show 0 < A*C*F+(N+O+M)*C*F+L*C*F by positivity]
  · let d := B*(D+F)+A*(C+D+F)
    have hd : 0 < d := by unfold d; positivity
    linarith only [show 0 < (B+C+D+F+A)*d+(B+C+D+F)*C*F by unfold d; positivity]
  · exact hz

/-- Translation by nonnegative dilution adds only nonnegative terms to the gap. -/
theorem shift_gap (a : Fin 7 → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (h₀ : a 0 = 1) (h₁ : 0 < a 1) (h₂ : 0 < a 2) (h₃ : 0 < a 3) (h₄ : 0 < a 4)
    (he : a 5 ≤ a 1 * a 4) :
    shift a m 5 ≤ shift a m 1 * shift a m 4 := by
  simp [shift,h₀]
  linarith only [he,show 0 ≤ m*(4*a 4+3*a 1*a 3)+m^2*(15*a 3+6*a 1*a 2)+
    m^3*(32*a 2+10*(a 1)^2)+70*m^4*a 1+84*m^5 by positivity]

/-- At every positive state the coefficient gap has the required sign. -/
theorem coefficient_gap {k : Fin 11 → ℝ} {m : ℝ} {x : Fin 8 → ℝ}
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hx : ∀ i, 0 < x i) :
    let a := (block k m x).charpoly.coeff
    a 1 ≤ a 5 * a 2 := by
  intro a
  have he (i : Fin 7) : a (6-i.val) = shift (base k x) m i := block_coeff k m x i
  have h₁ := he 1
  have h₄ := he 4
  have h₅ := he 5
  rw [show 6 - (1 : Fin 7).val = 5 by rfl] at h₁
  rw [show 6 - (4 : Fin 7).val = 2 by rfl] at h₄
  rw [show 6 - (5 : Fin 7).val = 1 by rfl] at h₅
  rw [h₁,h₄,h₅]
  have hA := hk 0
  have hB := hk 1
  have hC := hk 2
  have hD := hk 3
  have hF := hk 4
  have hG := mul_pos (hk 5) (hx 4)
  have hH := mul_pos (hk 5) (hx 3)
  have hI := hk 6
  have hJ := hk 7
  have hL := mul_pos (hk 8) (hx 6)
  have hM := mul_pos (hk 8) (hx 0)
  have hN := hk 9
  have hO := hk 10
  apply shift_gap _ hm (by simp [raw]) _ _ _ _
    (raw_gap hA hB hC hD hF hG hH hI hJ hL hM hN hO)
  all_goals
    simp only [raw,Fin.isValue,Matrix.cons_val]
    positivity

/-- At a positive equilibrium, a single strict determinant inequality
suffices for the six-dimensional stability conclusion. -/
theorem of_fifth {k : Fin 11 → ℝ} {m E R : ℝ} {x : Fin 8 → ℝ}
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hx : PositiveSteady k m E R x) :
    let a := (block k m x).charpoly.coeff
    0 < hurwitz6Δ₅ (a 5) (a 4) (a 3) (a 2) (a 1) (a 0) →
    IsHurwitz (block k m x) := by
  intro a ht
  have hf : 0 < a 0 := by
    simpa [a,Polynomial.coeff_zero_eq_eval_zero] using constant_positive hk hm hx
  exact of_two_minors hk hm hx
    (fourth_of_fifth (first_positive hk hm hx) hf (coefficient_gap hk hm hx.1)
      (second_positive hk hm hx.1) (third_positive hk hm hx.1) ht) ht

end LeanTheory.CRN.Design.Growth.Jacobian
