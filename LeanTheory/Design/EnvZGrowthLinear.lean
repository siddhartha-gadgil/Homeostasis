/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZGrowthFourth

/-! # The linear coefficient of the growth sextic -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Growth.Jacobian

/-- The removal balance controls the sole negative term of the linear coefficient. -/
theorem shift_linear_lower {A B C D F G H I J L M N O : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hF : 0 < F)
    (hG : 0 < G) (hH : 0 < H) (hI : 0 < I) (hJ : 0 < J)
    (hL : 0 < L) (hM : 0 < M) (hN : 0 < N) (hO : 0 < O)
    {m : ℝ} (hm : 0 ≤ m) :
    let a := raw A B C D F G H I J L M N O
    0 < shift a m 5 + H * J * B * L * O - H * J * C * ((A + m) * (N + O + m) + m * L) := by
  intro a
  let v := B+C+D+F
  let u := B*(D+F)
  let b := v+A
  let e := u+A*(C+D+F)+C*F
  let t := N+O+M
  let p := b+t+L
  let q := e+t*b+L*v
  let r := A*C*F+t*e+L*(u+C*F)
  have hv : 0 < v := by unfold v; positivity
  have hu : 0 < u := by unfold u; positivity
  have ht : 0 < t := by unfold t; positivity
  have hi : A*C ≤ e := by
    unfold e
    linarith only [hu,show 0 < A*(D+F)+C*F by positivity]
  have hj : N+O ≤ t := by unfold t; linarith only [hM]
  have hcv : C ≤ v := by unfold v; linarith only [hB,hD,hF]
  have hcb : C ≤ b := by unfold b; linarith only [hcv,hA]
  have hp : C ≤ p := by unfold p; linarith only [hcb,ht,hL]
  have hq : C*(A+N+O+L) ≤ q := by
    unfold q
    linarith only [hi,mul_le_mul_of_nonneg_left hcv hL.le,mul_le_mul hj hcb hC.le ht.le]
  have hr : A*C*(N+O) < r := by
    unfold r
    linarith only [mul_le_mul hj hi (mul_pos hA hC).le ht.le,
      show 0 < A*C*F+L*(u+C*F) by positivity]
  have hmain : C*((A+m)*(N+O+m)+m*L) < r+2*m*q+3*m^2*p := by
    linarith only [hr,mul_le_mul_of_nonneg_left hq hm,
      mul_le_mul_of_nonneg_left hp (sq_nonneg m),
      show 0 ≤ m*C*(A+N+O+L)+2*m^2*C by positivity]
  have h₅ : H*J*r-H*J*B*L*O ≤ a 5 := by
    simp only [a,raw,Fin.isValue,Matrix.cons_val]
    refine sub_le_sub ?_ le_rfl
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact le_add_of_nonneg_left (by positivity)
  have h₄ : H*J*q ≤ a 4 := by
    simp only [a,raw,Fin.isValue,Matrix.cons_val]
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact le_add_of_nonneg_left (by positivity)
  have h₃ : H*J*p ≤ a 3 := by
    simp only [a,raw,Fin.isValue,Matrix.cons_val]
    repeat apply le_add_of_le_of_nonneg _ (by positivity)
    exact le_rfl
  have h₁ : 0 < a 1 := by simp only [a,raw,Fin.isValue,Matrix.cons_val]; positivity
  have h₂ : 0 < a 2 := by simp only [a,raw,Fin.isValue,Matrix.cons_val]; positivity
  have h₀ : a 0 = 1 := rfl
  simp [shift,h₀]
  linarith only [mul_lt_mul_of_pos_left hmain (mul_pos hH hJ),h₅,
    mul_le_mul_of_nonneg_left h₄ hm,mul_le_mul_of_nonneg_left h₃ (sq_nonneg m),
    show 0 ≤ 4*m^3*a 2+5*m^4*a 1+6*m^5 by positivity]

/-- The removal balance controls the sole negative term of the linear coefficient. -/
theorem shift_linear {A B C D F G H I J L M N O : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hF : 0 < F)
    (hG : 0 < G) (hH : 0 < H) (hI : 0 < I) (hJ : 0 < J)
    (hL : 0 < L) (hM : 0 < M) (hN : 0 < N) (hO : 0 < O)
    {m : ℝ} (hm : 0 ≤ m) (hbal : B * L * O ≤ C * ((A + m) * (N + O + m) + m * L)) :
    let a := raw A B C D F G H I J L M N O
    0 < shift a m 5 := by
  have hi := shift_linear_lower hA hB hC hD hF hG hH hI hJ hL hM hN hO hm
  intro a
  change 0 < shift a m 5 + H * J * B * L * O - H * J * C * ((A + m) * (N + O + m) + m * L) at hi
  linarith only [hi,mul_le_mul_of_nonneg_left hbal (mul_pos hH hJ).le]

/-- Strict positivity of the linear coefficient at every positive equilibrium. -/
theorem linear_positive {k : Fin 11 → ℝ} {m E R : ℝ} {x : Fin 8 → ℝ}
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hx : PositiveSteady k m E R x) :
    0 < (block k m x).charpoly.coeff 1 := by
  have hi := block_coeff k m x 5
  rw [show 6 - (5 : Fin 7).val = 1 by rfl] at hi
  rw [hi]
  exact shift_linear (hk 0) (hk 1) (hk 2) (hk 3) (hk 4)
    (mul_pos (hk 5) (hx.1 4)) (mul_pos (hk 5) (hx.1 3)) (hk 6) (hk 7)
    (mul_pos (hk 8) (hx.1 6)) (mul_pos (hk 8) (hx.1 0)) (hk 9) (hk 10)
    hm (equilibrium_bounds hk hm hx).2.1


/-- The remaining determinant is the negative of the homogenized odd
quadratic at the pair (g,v), divided by the squared leading odd coefficient. -/
theorem fifth_identity (a b c d e f : ℝ) :
    let v := hurwitz6Δ₃ a b c d e
    let g := e * hurwitz6Δ₂ a b c - a ^ 2 * f
    a ^ 2 * hurwitz6Δ₅ a b c d e f = c * v * g - a * g ^ 2 - e * v ^ 2 := by
  simp only [hurwitz6Δ₂,hurwitz6Δ₃,hurwitz6Δ₅]
  ring

/-- It suffices to put the scalar ratio g/v inside the negative interval
of the quadratic obtained from the imaginary part on the imaginary axis. -/
theorem of_quadratic {k : Fin 11 → ℝ} {m E R : ℝ} {x : Fin 8 → ℝ}
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hx : PositiveSteady k m E R x) :
    let a := (block k m x).charpoly.coeff
    let v := hurwitz6Δ₃ (a 5) (a 4) (a 3) (a 2) (a 1)
    let g := a 1 * hurwitz6Δ₂ (a 5) (a 4) (a 3) - (a 5) ^ 2 * a 0
    a 5 * (g / v) ^ 2 + a 1 < a 3 * (g / v) → IsHurwitz (block k m x) := by
  intro a v g h
  have hv : 0 < v := third_positive hk hm hx.1
  have ha : 0 < a 5 := first_positive hk hm hx
  apply of_fifth hk hm hx
  apply pos_of_mul_pos_right _ (sq_nonneg (a 5))
  rw [fifth_identity]
  change 0 < a 3 * v * g - a 5 * g ^ 2 - a 1 * v ^ 2
  field_simp at h
  linarith only [h]

end LeanTheory.CRN.Design.Growth.Jacobian
