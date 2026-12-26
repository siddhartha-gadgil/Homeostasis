/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZGrowthCorners
public import LeanTheory.Certificates.KronBlocks
public import LeanTheory.Certificates.KernelFact

/-! # Polynomial expressions for the four growth sign tests -/

@[expose] public section
namespace LeanTheory.CRN.Design.Growth.Jacobian

open LeanTheory.Certificates.KronExpr

local instance : Add Ex := ⟨Ex.add⟩
local instance : Sub Ex := ⟨Ex.sub⟩
local instance : Mul Ex := ⟨Ex.mul⟩
local instance (n : ℕ) : OfNat Ex n := ⟨Ex.cst n⟩

private theorem eval_add (t : ℕ → ℝ) (a b : Ex) :
    (a+b).eval t = a.eval t + b.eval t := rfl

private theorem eval_sub (t : ℕ → ℝ) (a b : Ex) :
    (a-b).eval t = a.eval t - b.eval t := rfl

private theorem eval_mul (t : ℕ → ℝ) (a b : Ex) :
    (a*b).eval t = a.eval t * b.eval t := rfl

private theorem eval_num (t : ℕ → ℝ) (n : ℕ) :
    (ofNat(n) : Ex).eval t = (n : ℝ) := by
  change ((n : ℤ) : ℝ) = _
  simp

/-- The determinant expression uses the grouped second, third and fourth minors. -/
def detForm (a b c d r s x y : Ex) : Ex :=
  let u := a*b-c
  let v := c*u-a*a*d+a*x
  let w := d*v-x*(b*u-a*d+x)+a*u*y
  2*(x*w-y*(c*v-a*x*u+a*a*a*y)-r*v)-s

private theorem det_eval (t : ℕ → ℝ) (a b c d r s x y : Ex) :
    (detForm a b c d r s x y).eval t =
      corrected (a.eval t) (b.eval t) (c.eval t) (d.eval t) (r.eval t) (s.eval t)
        (x.eval t) (y.eval t) := by
  simp [detForm, eval_add, eval_sub, eval_mul, eval_num, corrected, hurwitz6Δ₃, hurwitz6Δ₅]
  ring

/-- Slots 0 through 12 are A,B,C,D,F,G,H,I,J,L,M,N,O. Slot 13 is growth.
The two flags select the lower linear and constant endpoints respectively. -/
def cornerForm (loE loF : Bool) : Ex :=
  let A := Ex.var 0
  let B := Ex.var 1
  let C := Ex.var 2
  let D := Ex.var 3
  let F := Ex.var 4
  let G := Ex.var 5
  let H := Ex.var 6
  let I := Ex.var 7
  let J := Ex.var 8
  let L := Ex.var 9
  let M := Ex.var 10
  let N := Ex.var 11
  let O := Ex.var 12
  let m := Ex.var 13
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
  let a₁ := z+p
  let a₂ := H*J+z*p+q+J*G+M*O
  let a₃ := H*J*p+z*q+r+J*G*p+M*O*(b+z)
  let a₄ := w+z*r+H*J*q+J*G*(d+t*b+L*v)+M*O*(e+b*z+J*G)
  let a₅ := z*w+H*J*r+J*G*(d*t+L*u)+M*O*(A*C*F+e*z+b*J*G)
  let a₆ := H*J*w+M*O*(A*C*F*z+d*J*G)+M*A*C*F*G*J
  let U := D+F+m
  let W := (A+m)*(N+O+m)+m*L
  let V := G*(J+m)+m*(I+J+m)
  let Z := G+I+J
  let K := A*C*F*G*J*M*(L*L)*((F+Z)*((B+C)*(B+C)*(B+C)+A*(B*B)+L*((B+C)*(B+C)))+
    C*L*(D*F+F*F+F*(G+J)+(G+I)*Z+J*(I+J)))
  let R := (C*F*z+J*G*(C+D+F))*(B*U*L*V*(M+m)-A*C*F*G*J*M)
  let gap := A*M*O-C*F*L
  let S := 2*K*(C*W-B*L*O)+G*J*(L*L)*(C*F*G+C*F*J+C*G*J+F*G*J)*
    (A*N+A*O+2*L*m+M*O)*(gap*gap)
  let m₂ := m*m
  let m₃ := m₂*m
  let m₄ := m₃*m
  let m₅ := m₄*m
  let E := a₅+2*m*a₄+3*m₂*a₃+4*m₃*a₂+5*m₄*a₁+6*m₅
  let T := (((((m+a₁)*m+a₂)*m+a₃)*m+a₄)*m+a₅)*m+a₆
  detForm (a₁+6*m) (a₂+5*m*a₁+15*m₂) (a₃+4*m*a₂+10*m₂*a₁+20*m₃)
    (a₄+3*m*a₃+6*m₂*a₂+10*m₃*a₁+15*m₄) R S
    (if loE then E-H*J*C*W else E) (if loF then T-H*J*C*F*W else T)

private theorem constant_raw (A B C D F G H I J L M N O : ℝ) :
    response A B C D F G H I J L M N O 0 =
      H*J*((N+O+M)*A*C*F-B*(D+F)*L*O) +
      M*O*(A*C*F*(G+H+I+J)+(B*(D+F)+A*(C+D+F))*J*G)+M*A*C*F*G*J := by
  simp [response,remainder]
  ring

private theorem linear_cancel (x y a b c d f : ℝ) :
    x-y+a+b+c+d+f+y = x+a+b+c+d+f := by ring

private theorem constant_cancel (x y H J B D F L O m w v u : ℝ) :
    (x+(y-H*J*B*L*O))*m+(H*J*(w-B*(D+F)*L*O)+v+u)+H*J*B*(D+F+m)*L*O =
    (x+y)*m+(H*J*w+v+u) := by ring

set_option maxHeartbeats 1000000 in
-- Match the two endpoints in each of the four tests.
/-- Evaluation of the expression trees supplies precisely the signs in the
local stability theorem. -/
theorem corners_of_form (t : ℕ → ℝ)
    (h : ∀ i j, 0 < (cornerForm i j).eval t) :
    cornerTests (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) (t 7)
      (t 8) (t 9) (t 10) (t 11) (t 12) (t 13) := by
  unfold cornerTests
  dsimp only
  intro x hx y hy
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  case' inl.inl => specialize h true true
  case' inl.inr => specialize h true false
  case' inr.inl => specialize h false true
  case' inr.inr => specialize h false false
  all_goals
    norm_num only [cornerForm,det_eval,eval_add,eval_sub,eval_mul,eval_num,Ex.eval,
      Bool.false_eq_true,ite_true,ite_false,shift,value,raw,Fin.isValue,Matrix.cons_val,
      constant_raw,linear_cancel,constant_cancel,pow_succ,pow_zero,one_mul,mul_one] at h ⊢
    exact h


/-- All terms have total degree fifteen. -/
theorem corner_weight (i j : Bool) :
    (cornerForm i j).wt (fun _ => (1,0,0)) = some (15,0,0) := by
  cases i <;> cases j <;> rfl

/-- Each rate has degree at most five. Variables outside the fourteen inputs
have zero degree. The second coordinate tracks all such variables together. -/
theorem corner_box (i j : Bool) (k : Fin 13) :
    (cornerForm i j).box (fun n => (if n = k.val then 1 else 0, if 13 < n then 1 else 0)) =
      (5,0) := by
  cases i <;> cases j <;> fin_cases k <;> rfl

/-- A uniform bound on the sum of absolute coefficients before cancellation. -/
theorem corner_size (i j : Bool) :
    (cornerForm i j).majN (fun _ => 1) < 2 ^ 47 := by
  cases i <;> cases j <;> kernel_fact

/-- A strict witness independent of growth for each polynomial. -/
theorem corner_witness (i j : Bool) :
    0 < (cornerForm i j).eval (fun n => if n = 13 then (0 : ℤ) else 1) := by
  apply (show ∀ z : ℤ, 0 < z.toNat → 0 < z by omega)
  cases i <;> cases j <;> kernel_fact

open MvPolynomial LeanTheory.Certificates.Kron2

/-- No rate degree exceeds five and the expansion uses only the declared inputs. -/
theorem corner_degrees (i j : Bool) :
    (∀ n < 13, degreeOf n (cornerForm i j).poly < 6) ∧
    (∀ n > 13, degreeOf n (cornerForm i j).poly = 0) := by
  have ht (k : Fin 13) (n : ℕ) (hn : 13 < n) :
      degreeOf k.val (cornerForm i j).poly ≤ 5 ∧ degreeOf n (cornerForm i j).poly ≤ 0 := by
    have h := (cornerForm i j).poly_box
      (fun a => (if a = k.val then 1 else 0, if 13 < a then 1 else 0))
      k.val n (by simp) (by simp [hn])
    rw [corner_box] at h
    exact h
  exact ⟨fun n hn => Nat.lt_succ_of_le (ht ⟨n,hn⟩ 14 (by norm_num)).1,
    fun n hn => Nat.eq_zero_of_le_zero (ht 0 n hn).2⟩

/-- The thirteen radix-six digits identify every monomial, including the
power of growth omitted from the index. -/
theorem corner_injective (i j : Bool) :
    Set.InjOn (Ex.index 6 13) (cornerForm i j).poly.support :=
  Ex.index_inj (Ex.poly_homogeneous _ (corner_weight i j))
    (corner_degrees i j).1 (corner_degrees i j).2

/-- Sections can be checked independently, in any order or with overlaps. -/
def SectionChecked (i j : Bool) (start width q : ℕ) : Prop :=
  let e := cornerForm i j
  width ≤ 2 ^ q ∧
  signMask 48 q (e.packed (e.sectionAt 6 13 start width)
    (fun d => Ex.index 6 13 d - start) 48) = offs (2 ^ 47) 48 q

/-- Coverage only needs to include the support, so empty sections can be omitted. -/
theorem corners_of_sections (t : ℕ → ℝ)
    (hp : ∀ n, n ≠ 13 → 0 < t n) (hm : 0 ≤ t 13)
    (h : ∀ i j, ∀ d ∈ (cornerForm i j).poly.support, ∃ start width q,
      start ≤ Ex.index 6 13 d ∧ Ex.index 6 13 d < start + width ∧
      SectionChecked i j start width q) :
    cornerTests (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) (t 7)
      (t 8) (t 9) (t 10) (t 11) (t 12) (t 13) := by
  apply corners_of_form
  intro i j
  apply Ex.pos_of_coeff _ 13 _ (corner_witness i j) t hp hm
  intro d hd
  obtain ⟨start,width,q,h₁,h₂,hw,ht⟩ := h i j d hd
  exact (cornerForm i j).section_nonneg (b := 48) (by norm_num)
    (corner_size i j) (corner_injective i j) hw ht d (Finset.mem_filter.mpr ⟨hd,h₁,h₂⟩)

/-- Kernel check of the first 6⁸ slots. The more expensive 6⁹ test lives
in the accompanying research notes. -/
theorem corner_prefix (i j : Bool) : SectionChecked i j 0 (6 ^ 8) 21 := by
  refine ⟨by norm_num, ?_⟩
  rw [Ex.prefix_eval _ (by norm_num) (by norm_num) (corner_degrees i j).1]
  cases i <;> cases j <;> kernel_fact

/-- A checked prefix leaves only sections meeting the rest of the support. -/
theorem corners_after_prefix (t : ℕ → ℝ)
    (hp : ∀ n, n ≠ 13 → 0 < t n) (hm : 0 ≤ t 13)
    {width q : ℕ} (first : ∀ i j, SectionChecked i j 0 width q)
    (h : ∀ i j, ∀ d ∈ (cornerForm i j).poly.support, width ≤ Ex.index 6 13 d →
      ∃ start size depth, start ≤ Ex.index 6 13 d ∧ Ex.index 6 13 d < start + size ∧
      SectionChecked i j start size depth) :
    cornerTests (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) (t 7)
      (t 8) (t 9) (t 10) (t 11) (t 12) (t 13) := by
  apply corners_of_sections t hp hm
  intro i j d hd
  rcases lt_or_ge (Ex.index 6 13 d) width with ht|ht
  · exact ⟨0,width,q,Nat.zero_le _,by simpa using ht,first i j⟩
  exact h i j d hd ht

end LeanTheory.CRN.Design.Growth.Jacobian
