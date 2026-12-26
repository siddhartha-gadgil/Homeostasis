/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Certificates.KronExpr
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Multivariate support and positivity for Kronecker expression trees -/

@[expose] public section
noncomputable section
namespace LeanTheory.Certificates.KronExpr.Ex

open MvPolynomial Finset

/-- Formal expansion over the integers, used only in the soundness proof. -/
def poly (e : Ex) : MvPolynomial ℕ ℤ := e.eval X

/-- Ring evaluation agrees with the expression tree. -/
theorem poly_eval {R : Type} [CommRing R] (e : Ex) (x : ℕ → R) :
    e.eval x = ∑ d ∈ e.poly.support, (e.poly.coeff d : R) * ∏ i ∈ d.support, x i ^ d i := by
  have he : e.eval x = eval₂Hom (Int.castRingHom R) x e.poly := by
    unfold poly
    induction e <;> simp only [eval,map_add,map_mul,map_sub,map_intCast,eval₂Hom_X', *]
  rw [he]
  exact eval₂_eq (Int.castRingHom R) x e.poly

/-- A successful total weight computation certifies homogeneity. -/
theorem poly_homogeneous (e : Ex) {d p q : ℕ}
    (h : e.wt (fun _ => (1, 0, 0)) = some (d, p, q)) : e.poly.IsHomogeneous d := by
  unfold poly
  induction e generalizing d p q with
  | var i =>
    simp only [wt,Option.some.injEq,Prod.mk.injEq] at h
    rw [← h.1]
    exact isHomogeneous_X ℤ i
  | cst k =>
    simp only [wt,Option.some.injEq,Prod.mk.injEq] at h
    rw [← h.1, eval, ← map_intCast (C : ℤ →+* MvPolynomial ℕ ℤ)]
    exact isHomogeneous_C _ _
  | add a b ia ib | sub a b ia ib =>
    rw [wt] at h
    generalize ea : wt (fun _ => (1, 0, 0)) a = va at h
    generalize eb : wt (fun _ => (1, 0, 0)) b = vb at h
    rcases va with _|⟨i,j,k⟩ <;> rcases vb with _|⟨l,m,n⟩ <;>
      simp only [comb,reduceCtorEq,Option.ite_none_right_eq_some,
        Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨⟨rfl,_,_⟩,rfl,rfl,rfl⟩ := h
    rw [eval]
    first | exact (ia ea).add (ib eb) | exact (ia ea).sub (ib eb)
  | mul a b ia ib =>
    rw [wt] at h
    generalize ea : wt (fun _ => (1, 0, 0)) a = va at h
    generalize eb : wt (fun _ => (1, 0, 0)) b = vb at h
    rcases va with _|⟨i,j,k⟩ <;> rcases vb with _|⟨l,m,n⟩ <;>
      simp only [wmul,reduceCtorEq,Option.some.injEq,Prod.mk.injEq] at h
    rw [← h.1,eval]
    exact (ia ea).mul (ib eb)

/-- The two coordinates of a computed degree box majorize any two
sets of variables covered by the input box. -/
theorem poly_box (e : Ex) (B : ℕ → ℕ × ℕ) (i j : ℕ)
    (hi : 1 ≤ (B i).1) (hj : 1 ≤ (B j).2) :
    degreeOf i e.poly ≤ (e.box B).1 ∧ degreeOf j e.poly ≤ (e.box B).2 := by
  unfold poly
  induction e with
  | var k =>
    simp only [eval,box,degreeOf_X]
    constructor
    · split <;> subst_vars <;> first | assumption | omega
    · split <;> subst_vars <;> first | assumption | omega
  | cst k =>
    rw [eval, ← map_intCast (C : ℤ →+* MvPolynomial ℕ ℤ)]
    simp only [degreeOf_C, Nat.zero_le, and_self]
  | add a b ha hb =>
    rw [eval,box]
    exact ⟨(degreeOf_add_le _ _ _).trans (max_le_max ha.1 hb.1),
      (degreeOf_add_le _ _ _).trans (max_le_max ha.2 hb.2)⟩
  | sub a b ha hb =>
    rw [eval,box,sub_eq_add_neg]
    constructor
    · refine (degreeOf_add_le _ _ _).trans ?_
      rw [degreeOf_neg]
      exact max_le_max ha.1 hb.1
    · refine (degreeOf_add_le _ _ _).trans ?_
      rw [degreeOf_neg]
      exact max_le_max ha.2 hb.2
  | mul a b ha hb =>
    rw [eval,box]
    exact ⟨(degreeOf_mul_le _ _ _).trans (Nat.add_le_add ha.1 hb.1),
      (degreeOf_mul_le _ _ _).trans (Nat.add_le_add ha.2 hb.2)⟩

/-- A positive evaluation at the all-ones point with one coordinate set to
zero guarantees strictness even if that coordinate vanishes. -/
theorem pos_of_coeff (e : Ex) (k : ℕ)
    (hc : ∀ d ∈ e.poly.support, 0 ≤ e.poly.coeff d)
    (hw : 0 < e.eval (fun n => if n = k then (0 : ℤ) else 1))
    (x : ℕ → ℝ) (hx : ∀ n, n ≠ k → 0 < x n) (hk : 0 ≤ x k) :
    0 < e.eval x := by
  rw [poly_eval] at hw ⊢
  have hp' : ∃ d ∈ e.poly.support, k ∉ d.support := by
    by_contra! h
    apply hw.ne'
    apply Finset.sum_eq_zero
    intro d hd
    have hm := h d hd
    apply mul_eq_zero_of_right
    exact Finset.prod_eq_zero hm (by simp [Finsupp.mem_support_iff.mp hm])
  obtain ⟨d,hd,hne⟩ := hp'
  apply Finset.sum_pos'
  · intro a ha
    apply mul_nonneg (by exact_mod_cast hc a ha)
    apply Finset.prod_nonneg
    intro n _
    apply pow_nonneg
    by_cases h : n = k
    · exact h.symm ▸ hk
    exact (hx n h).le
  · refine ⟨d, hd, mul_pos ?_ (Finset.prod_pos ?_)⟩
    · exact_mod_cast lt_of_le_of_ne (hc d hd) (Ne.symm (mem_support_iff.mp hd))
    · exact fun n hn => pow_pos (hx n (by rintro rfl; contradiction)) _

/-- The last variable will be recovered by homogeneity. -/
def index (base k : ℕ) (d : ℕ →₀ ℕ) := ∑ i ∈ range k, d i * base ^ i

theorem index_lt {base k : ℕ} {d : ℕ →₀ ℕ} (hd : ∀ i < k, d i < base) :
    index base k d < base ^ k := by
  induction k with
  | zero => simp [index]
  | succ k ih =>
    have h₀ := ih fun i hi => hd i (by omega)
    have h₁ := Nat.mul_le_mul_right (base ^ k) (hd k (by omega))
    unfold index at *
    rw [sum_range_succ,pow_succ', Nat.succ_mul] at *
    omega

/-- Equality of the packed index recovers each digit within the radix bound. -/
theorem index_digit {base k : ℕ} {d f : ℕ →₀ ℕ}
    (hd : ∀ i < k, d i < base) (hf : ∀ i < k, f i < base)
    (he : index base k d = index base k f) :
    ∀ i < k, d i = f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hd' := fun i (hi : i < k) => hd i (by omega)
    have hf' := fun i (hi : i < k) => hf i (by omega)
    have h₁ := index_lt hd'
    have h₂ := index_lt hf'
    have h₃ : index base k d + d k * base ^ k = index base k f + f k * base ^ k := by
      simpa only [index,sum_range_succ] using he
    have ht := congrArg (fun x => x % base ^ k) h₃
    simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂] at ht
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hh|rfl
    · exact ih hd' hf' ht i hh
    rw [ht] at h₃
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < base ^ i) (Nat.add_left_cancel h₃)

/-- The radix index is injective on the support even though the last
variable is omitted. Its exponent is the common degree minus the others. -/
theorem index_inj {e : Ex} {base k n : ℕ} (hh : e.poly.IsHomogeneous n)
    (hb : ∀ i < k, degreeOf i e.poly < base)
    (hz : ∀ i > k, degreeOf i e.poly = 0) :
    Set.InjOn (index base k) (e.poly.support : Set (ℕ →₀ ℕ)) := by
  have low (d) (hd : d ∈ e.poly.support) (i) (hi : i < k) :=
    (monomial_le_degreeOf i hd).trans_lt (hb i hi)
  have high (d) (hd : d ∈ e.poly.support) (i) (hi : i > k) : d i = 0 :=
    Nat.eq_zero_of_le_zero ((monomial_le_degreeOf i hd).trans (hz i hi).le)
  have total (d) (hd : d ∈ e.poly.support) : n = ∑ i ∈ range (k+1), d i := by
    rw [hh.degree_eq_sum_deg_support hd]
    apply sum_subset
    · intro i hi
      rw [mem_range]
      exact Nat.lt_succ_of_le (le_of_not_gt fun h => Finsupp.mem_support_iff.mp hi (high d hd i h))
    exact fun i _ hi => Finsupp.notMem_support_iff.mp hi
  intro d hd f hf he
  have h := index_digit (low d hd) (low f hf) he
  ext i
  rcases lt_trichotomy i k with h₁|rfl|h₁
  · exact h i h₁
  · have ht := (total d hd).symm.trans (total f hf)
    rw [sum_range_succ,sum_range_succ,
      sum_congr (s₂ := range i) rfl (fun j hj => h j (mem_range.mp hj))] at ht
    exact Nat.add_left_cancel ht
  · rw [high d hd i h₁,high f hf i h₁]

/-- Replace each subtraction by addition and each constant by its absolute value. -/
def envelope : Ex → MvPolynomial ℕ ℤ
  | var i => X i
  | cst z => C |z|
  | add a b | sub a b => a.envelope + b.envelope
  | mul a b => a.envelope * b.envelope

theorem envelope_bound (e : Ex) (d : ℕ →₀ ℕ) :
    |e.poly.coeff d| ≤ e.envelope.coeff d := by
  unfold poly
  induction e generalizing d with
  | var i =>
    simp [eval,envelope,coeff_X]
    split <;> simp
  | cst z =>
    rw [eval, ← map_intCast (C : ℤ →+* MvPolynomial ℕ ℤ), envelope]
    rw [coeff_C,coeff_C]
    split <;> simp
  | add a b ha hb =>
    simp only [eval,AddMonoidAlgebra.coeff_add,Finsupp.coe_add,Pi.add_apply,envelope]
    exact (abs_add_le _ _).trans (add_le_add (ha d) (hb d))
  | sub a b ha hb =>
    simp only [eval,AddMonoidAlgebra.coeff_sub,Finsupp.coe_sub,Pi.sub_apply,envelope,
      AddMonoidAlgebra.coeff_add,Finsupp.coe_add,Pi.add_apply]
    exact (abs_sub _ _).trans (add_le_add (ha d) (hb d))
  | mul a b ha hb =>
    rw [eval,envelope,coeff_mul,coeff_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro ij _
    rw [abs_mul]
    exact mul_le_mul (ha _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (ha _))

/-- The computable absolute majorant bounds every individual coefficient. -/
theorem coeff_le_majN (e : Ex) (d : ℕ →₀ ℕ) :
    (e.poly.coeff d).natAbs ≤ e.majN (fun _ => 1) := by
  have hi : eval₂Hom (RingHom.id ℤ) (fun _ => 1) e.envelope =
      (e.majN (fun _ => 1) : ℤ) := by
    induction e <;> simp_all [envelope,majN]
  change eval₂ _ _ _ = _ at hi
  rw [eval₂_eq] at hi
  simp only [eq_intCast,Int.cast_eq,one_pow,prod_const_one,mul_one] at hi
  have he : e.envelope.coeff d ≤ (e.majN (fun _ => 1) : ℤ) := by
    by_cases hd : d ∈ e.envelope.support
    · rw [← hi]
      exact single_le_sum (f := fun i => e.envelope.coeff i)
        (fun i _ => (abs_nonneg _).trans (envelope_bound e i)) hd
    rw [notMem_support_iff.mp hd]
    positivity
  have := (envelope_bound e d).trans he
  apply Int.ofNat_le.mp
  simpa using this

end LeanTheory.Certificates.KronExpr.Ex
