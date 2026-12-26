/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Certificates.KronBlocks

/-! # Extracting sections of polynomial expressions by degree

The coefficient of Xⁿ after replacing one input x by xX selects the
terms of degree n in x, retaining their original exponents. Zero branches
are discarded before the arithmetic on packed integers.
-/

@[expose] public section
namespace LeanTheory.Certificates.KronExpr.Ex
open Polynomial Finset Kron2

def plus : Ex → Ex → Ex
  | cst 0, y => y
  | x, cst 0 => x
  | x,y => add x y

def times : Ex → Ex → Ex
  | cst 0, _ => cst 0
  | _, cst 0 => cst 0
  | x,y => mul x y

def minus : Ex → Ex → Ex
  | x, cst 0 => x
  | x,y => sub x y

def total (f : ℕ → Ex) : ℕ → Ex
  | 0 => cst 0
  | n+1 => plus (total f n) (f n)

/-- Part of an expression of specified degree in variable k. -/
def slice (k : ℕ) : Ex → ℕ → Ex
  | var i, n => if n == (if i == k then 1 else 0) then var i else cst 0
  | cst z, n => if n == 0 then cst z else cst 0
  | add a b, n => plus (slice k a n) (slice k b n)
  | sub a b, n => minus (slice k a n) (slice k b n)
  | mul a b, n => total (fun i => times (slice k a i) (slice k b (n-i))) (n+1)

variable {R : Type} [CommRing R] (x : ℕ → R)

private theorem eval_plus (a b : Ex) : (plus a b).eval x = a.eval x + b.eval x := by
  unfold plus
  split <;> simp [eval]

private theorem eval_minus (a b : Ex) : (minus a b).eval x = a.eval x - b.eval x := by
  unfold minus
  split <;> simp [eval]

private theorem eval_times (a b : Ex) : (times a b).eval x = a.eval x * b.eval x := by
  unfold times
  split <;> simp [eval]

private theorem eval_total (f : ℕ → Ex) (n : ℕ) :
    (total f n).eval x = ∑ i ∈ range n, (f i).eval x := by
  induction n with
  | zero => simp [total,eval]
  | succ n ih => rw [total,eval_plus,ih,sum_range_succ]

/-- Extract by scaling a single input by a formal indeterminate. -/
theorem slice_eval (k : ℕ) (e : Ex) (n : ℕ) :
    (slice k e n).eval x =
      (e.eval (fun i => C (x i) * (if i = k then X else 1))).coeff n := by
  induction e generalizing n with
  | var i =>
    by_cases h : i = k
    · subst i
      by_cases hn : n = 1
      · simp [slice,eval,hn]
      simp [slice,eval,hn,coeff_C_mul,coeff_X,Ne.symm hn]
    · by_cases hn : n = 0 <;> simp [slice,eval,h,hn,coeff_C]
  | cst z =>
    rw [eval, ← map_intCast (C : R →+* R[X]), coeff_C]
    by_cases hn : n = 0 <;> simp [slice,eval,hn]
  | add a b ha hb => rw [slice,eval_plus,eval,coeff_add,ha,hb]
  | sub a b ha hb => rw [slice,eval_minus,eval,coeff_sub,ha,hb]
  | mul a b ha hb =>
    rw [slice,eval_total,eval,coeff_mul]
    refine Eq.trans ?_ (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        (a.eval (fun t => C (x t) * if t = k then X else 1)).coeff i *
        (b.eval (fun t => C (x t) * if t = k then X else 1)).coeff j) n).symm
    exact sum_congr rfl fun i _ => by rw [eval_times,ha,hb]


/-- A formula for evaluation valid in all commutative rings allows further
coefficient extractions without expanding the expression. -/
def Represents (e : Ex) (S : Finset (ℕ →₀ ℕ)) (c : (ℕ →₀ ℕ) → ℤ) : Prop :=
  ∀ {A : Type} [CommRing A] (y : ℕ → A),
    e.eval y = ∑ d ∈ S, (c d : A) * ∏ i ∈ d.support, y i ^ d i

private theorem scaled_term (k n : ℕ) (z : ℤ) (d : ℕ →₀ ℕ) :
    ((z : R[X]) * ∏ i ∈ d.support, (C (x i) * if i = k then X else 1) ^ d i).coeff n =
      if d k = n then (z : R) * ∏ i ∈ d.support, x i ^ d i else 0 := by
  have hpow : (∏ i ∈ d.support, (if i = k then (X : R[X]) else 1) ^ d i) = X ^ d k := by
    apply prod_eq_single k _ _ |>.trans
    · simp
    · intro i _ hi
      simp [hi]
    · intro hk
      simp [Finsupp.notMem_support_iff.mp hk]
  simp only [mul_pow,prod_mul_distrib,hpow,← map_pow,← map_prod,← mul_assoc]
  rw [← map_intCast (C : R →+* R[X]),← map_mul,coeff_C_mul_X_pow]
  simp only [eq_comm (a := n) (b := d k)]

theorem Represents.slice {e : Ex} {S : Finset (ℕ →₀ ℕ)} {c : (ℕ →₀ ℕ) → ℤ}
    (h : Represents e S c) (k n : ℕ) :
    Represents (Ex.slice k e n) (S.filter fun d => d k = n) c := by
  intro A _ y
  rw [slice_eval,h,Polynomial.finsetSum_coeff,sum_filter]
  exact sum_congr rfl fun d _ => scaled_term y k n (c d) d

/-- Extract a block by fixing a list of variable degrees. -/
def selectDegrees (e : Ex) : List (ℕ × ℕ) → Ex
  | [] => e
  | (k,n)::ks => selectDegrees (slice k e n) ks

theorem Represents.selectDegrees {e : Ex} {S : Finset (ℕ →₀ ℕ)} {c : (ℕ →₀ ℕ) → ℤ}
    (h : Represents e S c) (ks : List (ℕ × ℕ)) :
    Represents (e.selectDegrees ks) (S.filter fun d => ∀ p ∈ ks, d p.1 = p.2) c := by
  induction ks generalizing e S with
  | nil => simpa [Ex.selectDegrees]
  | cons p ks ih =>
    obtain ⟨k,n⟩ := p
    intro A _ y
    rw [Ex.selectDegrees,ih (h.slice k n) y,filter_filter]
    apply sum_congr _ (fun _ _ => rfl)
    exact filter_congr fun d _ => by simp


/-- Multiply every selected coefficient by the digit power of its low index.
Higher inputs are evaluated at one after their degrees have been fixed. -/
theorem packed_eval {e f : Ex} {S : Finset (ℕ →₀ ℕ)}
    (h : Represents f S (fun d => e.poly.coeff d)) (base r b : ℕ) :
    e.packed S (index base r) b = f.eval (prefixInput base r r b) := by
  rw [packed,h]
  apply sum_congr rfl
  intro d _
  rw [Int.cast_id]
  congr 1
  let g := fun i => prefixInput base r r b i ^ d i
  symm
  calc
    _ = ∏ i ∈ d.support ∪ range r, g i := by
      apply prod_subset subset_union_left
      intro i _ hi
      simp [Finsupp.notMem_support_iff.mp hi]
    _ = ∏ i ∈ range r, g i := by
      symm
      apply prod_subset subset_union_right
      intro i _ hi
      simp [g,prefixInput,mt mem_range.mpr hi]
    _ = _ := by
      rw [index,← prod_pow_eq_pow_sum]
      apply prod_congr rfl
      intro i hi
      simp only [g,prefixInput,mem_range.mp hi,ite_true,← pow_mul,mul_assoc,mul_comm]

/-- A single packed sign check verifies every term with prescribed high degrees. -/
theorem coeff_of_slice (e : Ex) {base k r b q : ℕ} (ks : List (ℕ × ℕ))
    (hr : r ≤ k) (hw : base ^ r ≤ 2 ^ q)
    (hb : 1 ≤ b) (hm : e.majN (fun _ => 1) < 2 ^ (b - 1))
    (hd : ∀ i < k, MvPolynomial.degreeOf i e.poly < base)
    (hi : Set.InjOn (index base k) e.poly.support)
    (cover : ∀ i, r ≤ i → i < k → ∃ n, (i, n) ∈ ks)
    (ht : signMask b q ((e.selectDegrees ks).eval (prefixInput base r r b)) =
      offs (2 ^ (b - 1)) b q) (d : ℕ →₀ ℕ) (hs : d ∈ e.poly.support)
    (hk : ∀ p ∈ ks, d p.1 = p.2) :
    0 ≤ e.poly.coeff d := by
  have he : Represents e e.poly.support (fun a => e.poly.coeff a) := fun _ => e.poly_eval _
  rw [← packed_eval (e := e) (he.selectDegrees ks)] at ht
  have hl (a) (ha : a ∈ e.poly.support) (i) (hi' : i < r) :=
    (MvPolynomial.monomial_le_degreeOf i ha).trans_lt (hd i (hi'.trans_le hr))
  refine coeff_of_block e _ _ hb hm ?_ ?_ ht d (mem_filter.mpr ⟨hs,hk⟩)
  · intro a ha f hf heq
    obtain ⟨ha,h₁⟩ := mem_filter.mp ha
    obtain ⟨hf,h₂⟩ := mem_filter.mp hf
    apply hi ha hf
    apply sum_congr rfl
    intro i hmem
    by_cases h : i < r
    · rw [index_digit (hl a ha) (hl f hf) heq i h]
    obtain ⟨n,hn⟩ := cover i (le_of_not_gt h) (mem_range.mp hmem)
    have hh : a i = f i := (h₁ (i,n) hn).trans (h₂ (i,n) hn).symm
    rw [hh]
  · intro a ha
    exact (index_lt (hl a (mem_filter.mp ha).1)).trans_le hw

/-- The first box coordinate bounds the sum of any three degrees,
counting multiplicities when indices coincide. -/
theorem three_degrees (e : Ex) (i j k : ℕ) (d : ℕ →₀ ℕ) (hd : d ∈ e.poly.support) :
    d i + d j + d k ≤
      (e.box (fun a => ((if a = i then 1 else 0) + (if a = j then 1 else 0) +
        (if a = k then 1 else 0), 0))).1 := by
  unfold poly at hd
  induction e generalizing d with
  | var a =>
    rw [eval,MvPolynomial.support_X,mem_singleton] at hd
    subst d
    simp only [box,Finsupp.single_apply,le_refl]
  | cst z =>
    rw [eval,← map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial ℕ ℤ),
      MvPolynomial.support_C] at hd
    split at hd
    · contradiction
    rw [mem_singleton] at hd
    subst d
    simp
  | add a b ha hb =>
    rw [eval] at hd
    rw [box]
    rcases mem_union.mp (MvPolynomial.support_add hd) with h|h
    · exact le_max_of_le_left (ha d h)
    · exact le_max_of_le_right (hb d h)
  | sub a b ha hb =>
    rw [eval] at hd
    rw [box]
    rcases mem_union.mp (MvPolynomial.support_sub _ _ _ hd) with h|h
    · exact le_max_of_le_left (ha d h)
    · exact le_max_of_le_right (hb d h)
  | mul a b ha hb =>
    rw [eval] at hd
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp (MvPolynomial.support_mul _ _ hd)
    simp only [box,Finsupp.add_apply]
    have h₁ := ha u hu
    have h₂ := hb v hv
    omega

end LeanTheory.Certificates.KronExpr.Ex
