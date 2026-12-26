/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZGrowthResolvent

/-! # Grouped coefficients of the fixed-total characteristic polynomial -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Growth.Jacobian

open Matrix

/-- Descending coefficients before shifting by growth. Grouping by
the nucleotide and transfer factors keeps the expressions small. -/
def raw (A B C D F G H I J L M N O : ℝ) : Fin 7 → ℝ :=
  let v := B+C+D+F
  let u := B*(D+F)
  let b := v+A
  let d := u+A*(C+D+F)
  let e := d+C*F
  let t := N+O+M
  let z := G+H+I+J
  let p := b+t+L
  let q := e+t*b+L*v
  let r := A*C*F+t*e+L*(u+C*F)
  let w := t*A*C*F
  ![1, z+p, H*J+z*p+q+J*G+M*O,
    H*J*p+z*q+r+J*G*p+M*O*(b+z),
    w+z*r+H*J*q+J*G*(d+t*b+L*v)+M*O*(e+b*z+J*G),
    z*w+H*J*r+J*G*(d*t+L*u)+M*O*(A*C*F+e*z+b*J*G)-H*J*B*L*O,
    response A B C D F G H I J L M N O 0]

/-- Horner evaluation, starting at the leading coefficient. -/
def value (a : Fin 7 → ℝ) (s : ℝ) : ℝ :=
  (((((a 0*s+a 1)*s+a 2)*s+a 3)*s+a 4)*s+a 5)*s+a 6

set_option maxHeartbeats 8000000 in
-- Expand the grouped determinant once, before translating the variable.
/-- The factorization gives all seven coefficients simultaneously. -/
theorem raw_eq (A B C D F G H I J L M N O s : ℝ) :
    response A B C D F G H I J L M N O s =
      value (raw A B C D F G H I J L M N O) s := by
  simp [value,raw,response,remainder]
  ring

/-- Translation by dilution in descending coefficient order. -/
def shift (a : Fin 7 → ℝ) (m : ℝ) : Fin 7 → ℝ :=
  ![a 0, a 1+6*m*a 0, a 2+5*m*a 1+15*m^2*a 0,
    a 3+4*m*a 2+10*m^2*a 1+20*m^3*a 0,
    a 4+3*m*a 3+6*m^2*a 2+10*m^3*a 1+15*m^4*a 0,
    a 5+2*m*a 4+3*m^2*a 3+4*m^3*a 2+5*m^4*a 1+6*m^5*a 0,
    value a m]

theorem shift_eq (a : Fin 7 → ℝ) (m s : ℝ) :
    value a (s+m) = value (shift a m) s := by
  simp [shift,value]
  ring

/-- Extract the coefficients using uniqueness over the infinite base field. -/
theorem extract {P : Polynomial ℝ} {a : Fin 7 → ℝ}
    (h : ∀ s, P.eval s = value a s) (i : Fin 7) :
    P.coeff (6-i.val) = a i := by
  open Polynomial in
    have hp : P = C (a 0)*X^6+C (a 1)*X^5+C (a 2)*X^4+C (a 3)*X^3+
        C (a 4)*X^2+C (a 5)*X^1+C (a 6)*X^0 := by
      apply Polynomial.funext
      intro s
      simp [h,value]
      ring
    rw [hp]
    fin_cases i <;> simp only [coeff_add,coeff_C_mul_X_pow] <;> norm_num

/-- Substitute the physical Jacobian entries before translating. -/
def base (k : Fin 11 → ℝ) (x : Fin 8 → ℝ) :=
  raw (k 0) (k 1) (k 2) (k 3) (k 4) (k 5*x 4) (k 5*x 3) (k 6)
    (k 7) (k 8*x 6) (k 8*x 0) (k 9) (k 10)

/-- The grouped coefficients agree with the actual restricted Jacobian. -/
theorem block_coeff (k : Fin 11 → ℝ) (m : ℝ) (x : Fin 8 → ℝ) (i : Fin 7) :
    (block k m x).charpoly.coeff (6-i.val) = shift (base k x) m i := by
  apply extract
  intro s
  rw [block,charpoly_sub_scalar,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_C,eval_charpoly,response_eq,raw_eq,shift_eq]
  rfl

/-- The second minor increases under a positive translation of the variable. -/
theorem shift_second (a : Fin 7 → ℝ) (ha : a 0 = 1) (m : ℝ) :
    hurwitz6Δ₂ (shift a m 1) (shift a m 2) (shift a m 3) =
      hurwitz6Δ₂ (a 1) (a 2) (a 3) + (5*(a 1)^2+2*a 2)*m + 35*a 1*m^2 + 70*m^3 := by
  simp [shift,ha,hurwitz6Δ₂]
  ring

/-- Positive decomposition of the second minor prior to growth. -/
theorem raw_second (A B C D F G H I J L M N O : ℝ) :
    let a := raw A B C D F G H I J L M N O
    let v := B+C+D+F
    let b := v+A
    let d := B*(D+F)+A*(C+D+F)
    let t := N+O+M
    let z := G+H+I+J
    let p := b+t+L
    hurwitz6Δ₂ (a 1) (a 2) (a 3) =
      z*H*J+z*p*(z+p)+b*d+v*C*F+L*A*(C+D+F)+p*(t*b+L*v)+J*G*z+M*O*(t+L) := by
  simp [raw,hurwitz6Δ₂]
  ring

/-- Positivity of the second Hurwitz minor needs no equilibrium identities. -/
theorem second_positive {k : Fin 11 → ℝ} {m : ℝ} {x : Fin 8 → ℝ}
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hx : ∀ i, 0 < x i) :
    let a := (block k m x).charpoly.coeff
    0 < hurwitz6Δ₂ (a 5) (a 4) (a 3) := by
  intro a
  have he (i : Fin 7) : a (6-i.val) = shift (base k x) m i := block_coeff k m x i
  have h₁ := he 1
  have h₂ := he 2
  have h₃ := he 3
  rw [show 6 - (1 : Fin 7).val = 5 by rfl] at h₁
  rw [show 6 - (2 : Fin 7).val = 4 by rfl] at h₂
  rw [show 6 - (3 : Fin 7).val = 3 by rfl] at h₃
  rw [h₁,h₂,h₃,shift_second _ (by simp [base,raw])]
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
    simp only [base, raw, Fin.isValue, cons_val_one, cons_val_zero]
    positivity
  have hb : 0 < base k x 2 := by
    simp only [base, raw, Fin.isValue, cons_val]
    positivity
  have hc : 0 < hurwitz6Δ₂ (base k x 1) (base k x 2) (base k x 3) := by
    unfold base
    rw [raw_second]
    positivity
  positivity

/-- Only the three highest nontrivial minors still require external checks. -/
theorem of_three_minors {k : Fin 11 → ℝ} {m E R : ℝ} {x : Fin 8 → ℝ}
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hx : PositiveSteady k m E R x) :
    let a := (block k m x).charpoly.coeff
    0 < hurwitz6Δ₃ (a 5) (a 4) (a 3) (a 2) (a 1) →
    0 < hurwitz6Δ₄ (a 5) (a 4) (a 3) (a 2) (a 1) (a 0) →
    0 < hurwitz6Δ₅ (a 5) (a 4) (a 3) (a 2) (a 1) (a 0) →
    IsHurwitz (block k m x) := by
  exact of_four_minors hk hm hx (second_positive hk hm hx.1)

end LeanTheory.CRN.Design.Growth.Jacobian
