/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZGrowthBlock

/-! # A factored determinant for the growth Jacobian -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Growth.Jacobian

open Matrix

/-- The part left after isolating the removal inequality.
All terms have nonnegative coefficients. -/
def remainder (A B C D F G H I J L M N O s : ℝ) :=
  let U := s + D + F
  let T := s + N + O
  let K := (s + A)*(C + U) + B*U
  let Z := s + G + H + I + J
  let P := s*K + C*F*(s + A)
  let V := s*(C + U) + B*U
  let R := K*(T + M) + L*V
  Z*s*((T + M)*P + L*s*(V + C*F)) +
    H*J*((T + M)*s*K + M*C*F*(s + A) + L*s*V) +
    R*J*G*s + M*(O*(P*Z + K*J*G) + A*C*F*G*J)

/-- The characteristic determinant evaluated at a shifted frequency. -/
def response (A B C D F G H I J L M N O s : ℝ) :=
  remainder A B C D F G H I J L M N O s +
    H*J*(C*F*((A+s)*(N+O+s)+s*L) - B*(D+F+s)*L*O)

set_option maxHeartbeats 16000000 in
-- Symbolic Laplace expansion and coefficient comparison in fourteen variables.
/-- Evaluate the characteristic determinant without expanding the positive part. -/
theorem response_eq (k : Fin 11 → ℝ) (x : Fin 8 → ℝ) (s : ℝ) :
    (scalar (Fin 6) s - kinetic k x).det =
      response (k 0) (k 1) (k 2) (k 3) (k 4) (k 5*x 4) (k 5*x 3) (k 6)
        (k 7) (k 8*x 6) (k 8*x 0) (k 9) (k 10) s := by
  unfold response remainder
  simp [det_succ_row_zero, Fin.sum_univ_succ, kinetic, scalar_apply, diagonal_apply,
    Fin.succAbove]
  ring

/-- At a positive equilibrium the constant coefficient is strictly
positive even when there is no growth. -/
theorem constant_positive {k : Fin 11 → ℝ} {m E R : ℝ} {x : Fin 8 → ℝ}
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hx : PositiveSteady k m E R x) :
    0 < (block k m x).charpoly.eval 0 := by
  rw [eval_charpoly,map_zero,zero_sub,block,neg_sub,response_eq,response]
  have hlo := (equilibrium_bounds hk hm hx).2.2.1
  apply add_pos_of_pos_of_nonneg
  · have h₀ := hk 0
    have h₁ := hk 1
    have h₂ := hk 2
    have h₃ := hk 3
    have h₄ := hk 4
    have h₅ := hk 5
    have h₆ := hk 6
    have h₇ := hk 7
    have h₈ := hk 8
    have h₉ := hk 9
    have h₁₀ := hk 10
    have ha := hx.1 0
    have hp := hx.1 3
    have hr := hx.1 4
    have hy := hx.1 6
    unfold remainder
    dsimp only
    positivity
  exact mul_nonneg (mul_pos (mul_pos (hk 5) (hx.1 3)) (hk 7)).le (sub_nonneg.mpr hlo)

/-- The full growth Jacobian is nonsingular at every positive equilibrium
with positive dilution. -/
theorem full_constant_positive {k : Fin 11 → ℝ} {m E R : ℝ} {x : Fin 8 → ℝ}
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hx : PositiveSteady k m E R x) :
    0 < (full k m x).charpoly.eval 0 := by
  rw [full_charpoly,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_C,zero_add]
  exact mul_pos (pow_pos hm _) (constant_positive hk hm.le hx)

/-- The first minor is the sum of the positive diagonal losses. -/
theorem first_positive {k : Fin 11 → ℝ} {m E R : ℝ} {x : Fin 8 → ℝ}
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hx : PositiveSteady k m E R x) :
    0 < (block k m x).charpoly.coeff 5 := by
  have ht := trace_eq_neg_charpoly_coeff (block k m x)
  norm_num only [Fintype.card_fin, Nat.reduceSub] at ht
  have hl : (block k m x).trace < 0 := by
    simp [trace,Fin.sum_univ_succ,block,kinetic,scalar_apply]
    linarith only [hk 0,hk 1,hk 2,hk 3,hk 4,hk 6,hk 7,hk 9,hk 10,hm,
      mul_pos (hk 5) (hx.1 3),mul_pos (hk 5) (hx.1 4),
      mul_pos (hk 8) (hx.1 0),mul_pos (hk 8) (hx.1 6)]
  linarith only [ht,hl]

/-- Evaluate the monic sextic in the exact format of the Routh test. -/
theorem sextic (J : Matrix (Fin 6) (Fin 6) ℝ) (z : ℂ) :
    let a := J.charpoly.coeff
    (z • 1 - toComplex J).det =
      z^6 + a 5*z^5 + a 4*z^4 + a 3*z^3 + a 2*z^2 + a 1*z + a 0 := by
  intro a
  have hd : J.charpoly.natDegree = 6 := by simp
  have hl := J.charpoly_monic.coeff_natDegree
  rw [hd] at hl
  rw [smul_one_eq_diagonal,← scalar_apply,← eval_charpoly,toComplex,charpoly_map]
  conv_lhs => rw [J.charpoly.as_sum_range_C_mul_X_pow,hd]
  simp [Finset.sum_range_succ,hl,a]
  ring

/-- Only four positivity checks remain for the full local stability result. -/
theorem of_four_minors {k : Fin 11 → ℝ} {m E R : ℝ} {x : Fin 8 → ℝ}
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hx : PositiveSteady k m E R x) :
    let a := (block k m x).charpoly.coeff
    0 < hurwitz6Δ₂ (a 5) (a 4) (a 3) →
    0 < hurwitz6Δ₃ (a 5) (a 4) (a 3) (a 2) (a 1) →
    0 < hurwitz6Δ₄ (a 5) (a 4) (a 3) (a 2) (a 1) (a 0) →
    0 < hurwitz6Δ₅ (a 5) (a 4) (a 3) (a 2) (a 1) (a 0) →
    IsHurwitz (block k m x) := by
  intro a h₂ h₃ h₄ h₅
  have h₆ : 0 < a 0 := by
    simpa [a,Polynomial.coeff_zero_eq_eval_zero] using constant_positive hk hm hx
  exact isHurwitz_of_charpoly6 (sextic _) (first_positive hk hm hx) h₆ h₂ h₃ h₄ h₅

end LeanTheory.CRN.Design.Growth.Jacobian
