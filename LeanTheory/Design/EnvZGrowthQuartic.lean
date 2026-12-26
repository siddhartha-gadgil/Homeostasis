/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZGrowthMinors

/-! # A quartic factor for the third growth Hurwitz minor -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Growth.Jacobian

/-- A quartic obtained by coupling the nucleotide branch to removal.
The hypothesis on the constant term of the cubic also covers zero dilution. -/
theorem quartic_third {b e f t v u o L : ℝ}
    (hb : 0 < b) (he : 0 < e) (hf : 0 < f) (ht : 0 < t)
    (hv : 0 < v) (hu : 0 < u) (ho : 0 < o) (hL : 0 < L)
    (hbe : 3 * f ≤ b * e) (hbb : 2 * e ≤ b ^ 2) (htt : 4 * o ≤ t ^ 2)
    (hvu : e + u ≤ b * v) (heu : u ≤ e) (hvf : f ≤ e * v) :
    let p := b + t + L
    let q := e + t * b + L * v + o
    let r := f + t * e + L * u + o * b
    let s := t * f + o * e
    0 < r * (p * q - r) - p ^ 2 * s := by
  intro p q r s
  let d := b*e-f
  have hd : 2*f ≤ d := by unfold d; linarith only [hbe]
  have hd' : 0 < d := by linarith only [hd,hf]
  let c₀ := (f+t*e+t^3)*d + b*(t^2*d-f*o) +
    o*(b*t*(b^2-2*e)+b^2*t^2+b*o*t+f*t)
  let c₁ := b*o*(b*v-e-u) + o*t*(b^2-e) + b*t*(e*v-f) +
    t^2*(b*e-2*f) + u*(b*e-2*f) + e*t*(e-u) +
    b^2*t*u + b*f*v + b*v*o*t + b*o^2 + b*t^2*u + e*f + e*v*t^2 +
    f*v*t + f*o + o*t*u
  let c₂ := o*(b*v-e) + u*(e-u) + t*(e*v-f) +
    b*v*u + b*t*u + f*v + v*t*u + o*u
  have h₀ : 0 < c₀ := by
    have hi : 0 ≤ t^2*d-f*o := by
      linarith only [mul_le_mul_of_nonneg_right htt hd'.le,
        mul_le_mul_of_nonneg_left hd ho.le,mul_pos hf ho]
    have hj := sub_nonneg.mpr hbb
    unfold c₀
    positivity
  have h₁ : 0 ≤ c₁ := by
    have ha : 0 ≤ b*v-e-u := by linarith only [hvu]
    have hc : 0 ≤ b^2-e := by linarith only [hbb,he]
    have hi : 0 ≤ b*e-2*f := by linarith only [hbe,hf]
    have hj := sub_nonneg.mpr hvf
    have hk := sub_nonneg.mpr heu
    unfold c₁
    positivity
  have h₂ : 0 ≤ c₂ := by
    have ha : 0 ≤ b*v-e := by linarith only [hvu,hu]
    have hj := sub_nonneg.mpr hvf
    have hk := sub_nonneg.mpr heu
    unfold c₂
    positivity
  have hid : r*(p*q-r)-p^2*s = c₀+L*c₁+L^2*c₂+L^3*v*u := by
    unfold p q r s c₀ c₁ c₂ d
    ring
  rw [hid]
  positivity

/-- The grouped quartic has a strict third minor and enough slack
in its first two coefficients to absorb the binding correction. -/
theorem quartic_bounds {A B C D F L M N O : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hF : 0 < F)
    (hL : 0 < L) (hM : 0 < M) (hN : 0 < N) (hO : 0 < O) :
    let v := B + C + D + F
    let b := v + A
    let u := B * (D + F) + C * F
    let e := u + A * (C + D + F)
    let t := N + O + M
    let p := b + t + L
    let q := e + t * b + L * v + M * O
    let r := A * C * F + t * e + L * u + M * O * b
    let s := t * (A * C * F) + M * O * e
    0 < r * (p * q - r) - p ^ 2 * s ∧ 3 * r ≤ p * q ∧ 4 * s ≤ p * r ∧
      B ^ 2 + L ^ 2 ≤ p ^ 2 - 2 * q ∧ B * L * O ≤ p * q - r ∧ O ≤ p := by
  intro v b u e t p q r s
  let o := M*O
  let f := A*C*F
  have hv : 0 < v := by unfold v; positivity
  have hb : 0 < b := by unfold b; positivity
  have hu : 0 < u := by unfold u; positivity
  have he : 0 < e := by unfold e; positivity
  have ht : 0 < t := by unfold t; positivity
  have ho : 0 < o := mul_pos hM hO
  have hf : 0 < f := by unfold f; positivity
  have hbe : 3*f ≤ b*e := by
    unfold f b e v u
    linarith only [show 0 ≤ (B+C+D+F+A)*(B*(D+F)+C*F) +
        (B+D+A)*A*(C+D+F)+A*D*(C+F)+A*(C*F) by positivity,
      mul_nonneg hA.le (sq_nonneg (C-F))]
  have hbb : B^2 + 2*e ≤ b^2 := by
    unfold b e v u
    rw [← sub_nonneg]
    ring_nf
    positivity
  have htt : 4*o ≤ t^2 := by
    unfold o t
    linarith only [sq_nonneg (M-O),show 0 ≤ N^2+2*N*(O+M) by positivity]
  have hvu : e+u ≤ b*v := by
    unfold b e v u
    rw [← sub_nonneg]
    ring_nf
    positivity
  have heu : u ≤ e := by unfold e; exact le_add_of_nonneg_right (by positivity)
  have hvf : f ≤ e*v := by
    unfold f e u v
    rw [← sub_nonneg]
    ring_nf
    positivity
  have hbb' : 2*e ≤ b^2 := by linarith only [hbb,sq_nonneg B]
  have h₀ := quartic_third hb he hf ht hv hu ho hL hbe hbb' htt hvu heu hvf
  have h₁ : 3*r ≤ p*q := by
    change 3*(f+t*e+L*u+o*b) ≤ (b+t+L)*(e+t*b+L*v+o)
    linarith only [hbe,mul_le_mul_of_nonneg_left hbb' ht.le,
      mul_le_mul_of_nonneg_left htt hb.le,mul_le_mul_of_nonneg_left hvu hL.le,
      mul_le_mul_of_nonneg_left heu hL.le,
      show 0 ≤ 2*o*b+t*o+L*(t*v+t*b+o)+L^2*v by positivity]
  have h₂ : 4*s ≤ p*r := by
    change 4*(t*f+o*e) ≤ (b+t+L)*(f+t*e+L*u+o*b)
    linarith only [mul_le_mul_of_nonneg_left hbe ht.le,
      mul_le_mul_of_nonneg_right htt he.le,
      show 0 ≤ b*f+(b+t)*(L*u+o*b)+L*(f+t*e+L*u+o*b) by positivity]
  have h₃ : B^2+L^2 ≤ p^2-2*q := by
    change B^2+L^2 ≤ (b+t+L)^2-2*(e+t*b+L*v+o)
    have hi : v ≤ b := by unfold b; linarith only [hA]
    linarith only [hbb,htt,ho,mul_le_mul_of_nonneg_left hi hL.le,mul_pos ht hL]
  have hlo : B*L*O ≤ p*q-r := by
    change B*L*O ≤ (b+t+L)*(e+t*b+L*v+o)-(f+t*e+L*u+o*b)
    have hi : B*O ≤ b*t := mul_le_mul
      (by unfold b v; linarith only [hA,hC,hD,hF])
      (by unfold t; linarith only [hM,hN]) hO.le hb.le
    linarith only [mul_le_mul_of_nonneg_left hi hL.le,hbe,hf,
      mul_le_mul_of_nonneg_left heu hL.le,
      show 0 ≤ t*b^2 + t^2*b + (b+t+L)*L*v + (t+L)*o by positivity]
  exact ⟨h₀,h₁,h₂,h₃,hlo,by unfold p t; linarith only [hb,hL,hN,hM]⟩

/-- Multiplying by a quadratic preserves the third minor with enough
margin to absorb the two corrections in the transfer branch. -/
theorem third_product {p q r s z y d e g : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hz : 0 < z) (hy : 0 < y) (hg : 0 < g)
    (h₀ : 0 < r * (p * q - r) - p ^ 2 * s) (h₁ : 3 * r ≤ p * q) (h₂ : 4 * s ≤ p * r)
    (h₃ : g ≤ p * (p ^ 2 - 2 * q)) (h₄ : g ≤ p * q - r) (h₅ : 4 * y ≤ z ^ 2)
    (hd : d ≤ y * q + z * r + s)
    (he : (z + p) * d - e ≤ (z + p) * (y * q + z * r + s) - (y * r + z * s) + y * g) :
    let a := z + p
    let b := y + z * p + q
    let c := y * p + z * q + r
    0 < hurwitz6Δ₃ a b c d e ∧ 3 * c ≤ a * b ∧ 4 * d ≤ a * c ∧ 2 * d ≤ b ^ 2 := by
  intro a b c
  have hu : 0 < p*q-r := hg.trans_le h₄
  have hpq : 0 ≤ p^2-2*q :=
    nonneg_of_mul_nonneg_right (hg.le.trans h₃) hp
  have ht : p*s ≤ q*(p*q-r) := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h₀,sq_nonneg (p*q-r)]
  have hq' : 2*s ≤ q^2 := by
    apply le_of_mul_le_mul_left _ (pow_pos hp 2)
    linarith only [h₀,sq_nonneg (p*q-2*r),mul_pos (pow_pos hp 2) hs]
  refine ⟨?_,?_,?_,?_⟩
  · unfold hurwitz6Δ₃ a b c
    linarith only [h₀,mul_le_mul_of_nonneg_left he (add_pos hz hp).le,
      mul_le_mul_of_nonneg_left h₃ (mul_pos hz hy).le,
      mul_le_mul_of_nonneg_left h₄ (mul_pos hp hy).le,
      mul_le_mul_of_nonneg_right h₅ (mul_pos hp hu).le,
      mul_le_mul_of_nonneg_left ht hz.le,
      show 0 ≤ z*(p*y^2+2*r*y)+z^2*p^2*y+z^3*(p*q-r) by positivity,
      mul_pos (mul_pos hp hy) hu]
  · unfold a b c
    linarith only [h₁,mul_nonneg hz.le hpq,mul_le_mul_of_nonneg_left h₅ hp.le,
      mul_pos hp hy,mul_pos hz hy]
  · unfold a c
    linarith only [hd,h₂,mul_le_mul_of_nonneg_left h₅ hq.le,
      mul_le_mul_of_nonneg_left h₁ hz.le,show 0 ≤ z*y*p+y*p^2 by positivity]
  unfold b
  linarith only [hd,hq',mul_pos hz hu,
    show 0 ≤ y^2+(z*p)^2+2*y*z*p by positivity]

end LeanTheory.CRN.Design.Growth.Jacobian
