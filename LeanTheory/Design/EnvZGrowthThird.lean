/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZGrowthQuartic

/-! # Positivity of the third growth Hurwitz minor -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Growth.Jacobian

/-- Compare the grouped coefficients before substituting kinetic rates. -/
private theorem match_third {p q r s z y A B C F G H J L M O b t a₁ a₂ a₃ a₄ a₅ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hz : 0 < z) (hy : 0 < y)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hF : 0 < F)
    (hG : 0 < G) (hH : 0 < H) (hJ : 0 < J) (hL : 0 < L) (hM : 0 < M) (hO : 0 < O)
    (h₀ : 0 < r * (p * q - r) - p ^ 2 * s) (h₁ : 3 * r ≤ p * q) (h₂ : 4 * s ≤ p * r)
    (hgap : B * L * O ≤ p * (p ^ 2 - 2 * q)) (h₄ : B * L * O ≤ p * q - r) (hdisc : 4 * y ≤ z ^ 2)
    (ht₀ : A + t + L ≤ z + p) (ht₁ : b ≤ z + p) (ht₂ : H * J ≤ y)
    (hlow : -(H * J * B * L * O) ≤ a₅) (hbo : H * J + B * O ≤ y + z * p + q) (hj : L ≤ z + p)
    (ha : a₁ = z + p)
    (hb' : a₂ = y + z * p + q)
    (hc : a₃ = y * p + z * q + r)
    (hd : a₄ = y * q + z * r + s - J * G * C * F - H * J * M * O)
    (hf : a₅ = y * r + z * s - J * G * C * F * (A + t + L) - H * J * M * O * b +
      M * O * A * C * F - H * J * B * L * O)
    : 0 < hurwitz6Δ₃ a₁ a₂ a₃ a₄ a₅ ∧
    3 * a₃ ≤ a₁ * a₂ ∧ 4 * a₄ ≤ a₁ * a₃ ∧ 2 * a₄ ≤ (a₂) ^ 2 ∧
    0 ≤ a₁ * (a₂) ^ 2 + 4 * a₅ := by
  have hcorr : (z+p)*a₄-a₅ ≤ (z+p)*(y*q+z*r+s)-(y*r+z*s)+y*(B*L*O) := by
    rw [hd,hf]
    linarith only [mul_le_mul_of_nonneg_left ht₀ (show 0 ≤ J*G*C*F by positivity),
      mul_le_mul_of_nonneg_left ht₁ (show 0 ≤ H*J*M*O by positivity),
      mul_le_mul_of_nonneg_right ht₂ (show 0 ≤ B*L*O by positivity),
      show 0 ≤ M*O*A*C*F by positivity]
  have hmain := third_product hp hq hr hs hz hy (show 0 < B*L*O by positivity)
    h₀ h₁ h₂ hgap h₄ hdisc (d := a₄)
    (by linarith only [hd,show 0 ≤ J*G*C*F+H*J*M*O by positivity]) hcorr
  rw [ha,hb',hc]
  refine ⟨hmain.1,hmain.2.1,hmain.2.2.1,hmain.2.2.2,?_⟩
  linarith only [hlow,mul_le_mul hj (pow_le_pow_left₀ (by positivity) hbo 2)
    (sq_nonneg _) (add_pos hz hp).le,mul_nonneg hL.le (sq_nonneg (H*J-B*O))]

set_option maxHeartbeats 500000 in
-- Compare all five grouped coefficients of the two factors.
/-- At zero growth the decomposition gives a strict sign plus the
three inequalities used to translate the polynomial. -/
theorem unshifted_third {A B C D F G H I J L M N O : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hF : 0 < F)
    (hG : 0 < G) (hH : 0 < H) (hI : 0 < I) (hJ : 0 < J)
    (hL : 0 < L) (hM : 0 < M) (hN : 0 < N) (hO : 0 < O) :
    let a := raw A B C D F G H I J L M N O
    0 < hurwitz6Δ₃ (a 1) (a 2) (a 3) (a 4) (a 5) ∧
    3 * a 3 ≤ a 1 * a 2 ∧ 4 * a 4 ≤ a 1 * a 3 ∧ 2 * a 4 ≤ (a 2) ^ 2 ∧
    0 ≤ a 1 * (a 2) ^ 2 + 4 * a 5 := by
  intro a
  let v := B+C+D+F
  let b := v+A
  let u := B*(D+F)+C*F
  let e := u+A*(C+D+F)
  let t := N+O+M
  let p := b+t+L
  let q := e+t*b+L*v+M*O
  let r := A*C*F+t*e+L*u+M*O*b
  let s := t*(A*C*F)+M*O*e
  let z := G+H+I+J
  let y := H*J+J*G
  have hv : 0 < v := by unfold v; positivity
  have hb : 0 < b := by unfold b; positivity
  have hu : 0 < u := by unfold u; positivity
  have he : 0 < e := by unfold e; positivity
  have ht : 0 < t := by unfold t; positivity
  have hp : 0 < p := by unfold p; positivity
  have hq : 0 < q := by unfold q; positivity
  have hr : 0 < r := by unfold r; positivity
  have hs : 0 < s := by unfold s; positivity
  have hz : 0 < z := by unfold z; positivity
  have hy : 0 < y := by unfold y; positivity
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := quartic_bounds hA hB hC hD hF hL hM hN hO
  have hgap : B*L*O ≤ p*(p^2-2*q) := by
    change B^2+L^2 ≤ p^2-2*q at h₃
    change O ≤ p at h₅
    linarith only [mul_le_mul_of_nonneg_left h₃ hp.le,
      mul_le_mul_of_nonneg_left h₅ (mul_pos hB hL).le,
      mul_nonneg hp.le (sq_nonneg (B-L)),show 0 < p*B*L by positivity]
  have hdisc : 4*y ≤ z^2 := by
    unfold y z
    linarith only [sq_nonneg (G+H-J),show 0 ≤ I^2+2*I*(G+H+J) by positivity]
  have ha : a 1 = z+p := by simp [a,raw,z,p,b,v,t]
  have hb' : a 2 = y+z*p+q := by
    simp [a,raw,z,p,b,v,t,y,q,e,u]
    ring
  have hc : a 3 = y*p+z*q+r := by
    simp [a,raw,z,p,b,v,t,y,q,e,u,r]
    ring
  have hd : a 4 = y*q+z*r+s-J*G*C*F-H*J*M*O := by
    simp [a,raw,z,b,v,t,y,q,e,u,r,s]
    ring
  have hf : a 5 = y*r+z*s-J*G*C*F*(A+t+L)-H*J*M*O*b+M*O*A*C*F-H*J*B*L*O := by
    simp [a,raw,z,b,v,t,y,e,u,r,s]
    ring
  have hlow : -(H*J*B*L*O) ≤ a 5 := by
    simp only [a, raw, Fin.isValue, Matrix.cons_val]
    rw [sub_eq_add_neg]
    exact le_add_of_nonneg_left (by positivity)
  have hbo : H*J+B*O ≤ y+z*p+q := by
    have hi : B*O ≤ b*t := mul_le_mul
      (by unfold b v; linarith only [hA,hC,hD,hF])
      (by unfold t; linarith only [hM,hN]) hO.le hb.le
    unfold y q
    linarith only [hi,he,mul_pos hJ hG,mul_pos hz hp,mul_pos hL hv,mul_pos hM hO]
  have hj : L ≤ z+p := by unfold p; linarith only [hz,hb,ht]
  exact match_third hp hq hr hs hz hy hA hB hC hF hG hH hJ hL hM hO
    h₀ h₁ h₂ hgap h₄ hdisc (by unfold p b; linarith only [hz,hv])
    (by unfold p; linarith only [hz,ht,hL]) (by unfold y; linarith only [mul_pos hJ hG])
    hlow hbo hj ha hb' hc hd hf

/-- Translation of the sextic preserves the sign under the grouped
coefficient inequalities. The linear term tolerates a negative fifth coefficient. -/
theorem translation_third (a : Fin 7 → ℝ) (m : ℝ) (hm : 0 ≤ m)
    (ha : a 0 = 1) (h₁ : 0 < a 1) (h₂ : 0 < a 2) (h₃ : 0 < a 3)
    (h₀ : 0 < hurwitz6Δ₃ (a 1) (a 2) (a 3) (a 4) (a 5))
    (hc : 3 * a 3 ≤ a 1 * a 2) (hd : 4 * a 4 ≤ a 1 * a 3)
    (hd' : 2 * a 4 ≤ (a 2) ^ 2) (he : 0 ≤ a 1 * (a 2) ^ 2 + 4 * a 5) :
    let b := shift a m
    0 < hurwitz6Δ₃ (b 1) (b 2) (b 3) (b 4) (b 5) := by
  intro b
  let t := 2*(a 1)^2*a 3 + 4*a 1*(a 2)^2 - 2*a 2*a 3 - 10*a 1*a 4 + 6*a 5
  let u := 24*(a 1)^2*a 2 - 8*a 1*a 3 + 8*(a 2)^2 - 24*a 4
  let v := 40*(a 1)^3+112*a 1*a 2-40*a 3
  have ht : 0 ≤ t := by
    unfold t
    linarith only [mul_le_mul_of_nonneg_left hc h₂.le,mul_le_mul_of_nonneg_left hd h₁.le,
      mul_le_mul_of_nonneg_left hd' h₁.le,he,mul_pos h₁ (pow_pos h₂ 2)]
  have hu : 0 ≤ u := by
    unfold u
    linarith only [mul_le_mul_of_nonneg_left hc h₁.le,hd,sq_nonneg (a 2),mul_pos h₁ h₃]
  have hv : 0 ≤ v := by
    unfold v
    linarith only [hc,h₃,pow_pos h₁ 3]
  have hi : hurwitz6Δ₃ (b 1) (b 2) (b 3) (b 4) (b 5) =
      hurwitz6Δ₃ (a 1) (a 2) (a 3) (a 4) (a 5) +
      m*t + m^2*u + m^3*v + m^4*(320*(a 1)^2+128*a 2) + 896*m^5*a 1 + 896*m^6 := by
    simp [b,shift,ha,t,u,v,hurwitz6Δ₃]
    ring
  rw [hi]
  positivity


/-- Strict positivity of the third minor at any positive state. -/
theorem third_positive {k : Fin 11 → ℝ} {m : ℝ} {x : Fin 8 → ℝ}
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hx : ∀ i, 0 < x i) :
    let a := (block k m x).charpoly.coeff
    0 < hurwitz6Δ₃ (a 5) (a 4) (a 3) (a 2) (a 1) := by
  intro a
  have he (i : Fin 7) : a (6-i.val) = shift (base k x) m i := block_coeff k m x i
  have h₁ := he 1
  have h₂ := he 2
  have h₃ := he 3
  rw [show 6 - (1 : Fin 7).val = 5 by rfl] at h₁
  rw [show 6 - (2 : Fin 7).val = 4 by rfl] at h₂
  rw [show 6 - (3 : Fin 7).val = 3 by rfl] at h₃
  have h₄ := he 4
  have h₅ := he 5
  rw [show 6 - (4 : Fin 7).val = 2 by rfl] at h₄
  rw [show 6 - (5 : Fin 7).val = 1 by rfl] at h₅
  rw [h₁,h₂,h₃,h₄,h₅]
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
  have ha : 0 < base k x 1 := by
    simp only [base, raw, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    positivity
  have hb : 0 < base k x 2 := by
    simp only [base, raw, Fin.isValue, Matrix.cons_val]
    positivity
  have hc : 0 < base k x 3 := by
    simp only [base, raw, Fin.isValue, Matrix.cons_val]
    positivity
  obtain ⟨h₀,hu,hv,hw,ht⟩ := unshifted_third hA hB hC hD hF hG hH hI hJ hL hM hN hO
  exact translation_third (base k x) m hm (by simp [base,raw]) ha hb hc h₀ hu hv hw ht

/-- For the local theorem only the fourth and fifth minor tests remain. -/
theorem of_two_minors {k : Fin 11 → ℝ} {m E R : ℝ} {x : Fin 8 → ℝ}
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hx : PositiveSteady k m E R x) :
    let a := (block k m x).charpoly.coeff
    0 < hurwitz6Δ₄ (a 5) (a 4) (a 3) (a 2) (a 1) (a 0) →
    0 < hurwitz6Δ₅ (a 5) (a 4) (a 3) (a 2) (a 1) (a 0) →
    IsHurwitz (block k m x) := by
  exact of_three_minors hk hm hx (third_positive hk hm hx.1)

end LeanTheory.CRN.Design.Growth.Jacobian
