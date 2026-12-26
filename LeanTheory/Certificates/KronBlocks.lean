/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Certificates.KronSupport
public import LeanTheory.Certificates.KronSigns

/-! # Coefficient sign certificates on blocks of monomials -/

@[expose] public section
noncomputable section
namespace LeanTheory.Certificates.KronExpr.Ex

open Finset Kron2

/-- Evaluate an arbitrary collection of monomials at a common digit width. -/
def packed (e : Ex) (S : Finset (ℕ →₀ ℕ)) (slot : (ℕ →₀ ℕ) → ℕ) (b : ℕ) :=
  ∑ d ∈ S, e.poly.coeff d * ((2 : ℤ) ^ b) ^ slot d

/-- Certify one block. The only restriction on the numbering within a block
is injectivity on its support. -/
theorem coeff_of_block (e : Ex) (S : Finset (ℕ →₀ ℕ)) (slot : (ℕ →₀ ℕ) → ℕ)
    {b q : ℕ} (hb : 1 ≤ b) (hm : e.majN (fun _ => 1) < 2 ^ (b - 1))
    (hinj : Set.InjOn slot S) (hsize : ∀ d ∈ S, slot d < 2 ^ q)
    (ht : signMask b q (e.packed S slot b) = offs (2 ^ (b - 1)) b q) :
    ∀ d ∈ S, 0 ≤ e.poly.coeff d := by
  classical
  let c := fun n => if n ∈ S.image slot then e.poly.coeff (Function.invFunOn slot S n) else 0
  have he (d) (hd : d ∈ S) : c (slot d) = e.poly.coeff d := by
    unfold c
    rw [ite_eq_left (mem_image_of_mem slot hd),hinj.leftInvOn_invFunOn hd]
  have hc (n) : (c n).natAbs < 2 ^ (b-1) := by
    unfold c
    split
    · exact (coeff_le_majN _ _).trans_lt hm
    · simp
  have hx : e.packed S slot b = ∑ n ∈ range (2 ^ q), c n * ((2 : ℤ) ^ b) ^ n := by
    have sub : S.image slot ⊆ range (2 ^ q) := by
      intro n hn
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hn
      exact mem_range.mpr (hsize d hd)
    rw [← sum_subset sub, sum_image hinj]
    · exact sum_congr rfl fun d hd => by rw [he d hd]
    · intro n _ hn
      unfold c
      rw [ite_eq_right hn,zero_mul]
  intro d hd
  rw [← he d hd]
  exact nonneg_of_signMask hb c hc hx ht _ (hsize d hd)

/-- A contiguous section of the radix expansion. -/
def sectionAt (e : Ex) (base k start width : ℕ) :=
  e.poly.support.filter fun d => start ≤ index base k d ∧ index base k d < start + width

/-- A successful check of a section covers all its coefficients. -/
theorem section_nonneg (e : Ex) {base k b q start width : ℕ}
    (hb : 1 ≤ b) (hm : e.majN (fun _ => 1) < 2 ^ (b - 1))
    (hi : Set.InjOn (index base k) e.poly.support)
    (hw : width ≤ 2 ^ q)
    (ht : signMask b q (e.packed (e.sectionAt base k start width)
      (fun d => index base k d - start) b) = offs (2 ^ (b - 1)) b q) :
    ∀ d ∈ e.sectionAt base k start width, 0 ≤ e.poly.coeff d := by
  apply coeff_of_block _ _ _ hb hm _ _ ht
  · intro d hd f hf he
    obtain ⟨hd,h₁,_⟩ := mem_filter.mp hd
    obtain ⟨hf,h₂,_⟩ := mem_filter.mp hf
    apply hi hd hf
    dsimp only at he
    omega
  · intro d hd
    obtain ⟨_,_,hlt⟩ := mem_filter.mp hd
    omega

/-- Setting the higher radix variables to zero extracts the first section. -/
def prefixInput (base k r b i : ℕ) : ℤ :=
  if i < r then ((2 : ℤ) ^ b) ^ (base ^ i) else if i < k then 0 else 1

private theorem prefix_prod (d : ℕ →₀ ℕ) {base k r b : ℕ} (hr : r ≤ k)
    (hd : ∀ i < k, d i < base) (hp : 0 < base) :
    (∏ i ∈ d.support, prefixInput base k r b i ^ d i) =
      if index base k d < base ^ r then ((2 : ℤ) ^ b) ^ index base k d else 0 := by
  by_cases h : ∃ i, r ≤ i ∧ i < k ∧ d i ≠ 0
  · obtain ⟨i,hi,hi',hn⟩ := h
    have ht : base ^ r ≤ index base k d := calc
      _ ≤ base ^ i := Nat.pow_le_pow_right hp hi
      _ ≤ d i * base ^ i := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ _ := single_le_sum (f := fun j => d j * base ^ j) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr hi')
    rw [ite_eq_right (not_lt.mpr ht)]
    exact prod_eq_zero (Finsupp.mem_support_iff.mpr hn)
      (by simp [prefixInput,not_lt.mpr hi,hi',hn])
  push Not at h
  have he : index base k d = index base r d := by
    symm
    apply sum_subset (range_mono hr)
    intro i hi hn
    rw [h i (not_lt.mp (mt mem_range.mpr hn)) (mem_range.mp hi),zero_mul]
  rw [he,ite_eq_left (index_lt (fun i hi => hd i (hi.trans_le hr)))]
  let f := fun i => prefixInput base k r b i ^ d i
  calc
    _ = ∏ i ∈ d.support ∪ range r, f i := by
      apply prod_subset subset_union_left
      intro i _ hi
      simp [ Finsupp.notMem_support_iff.mp hi]
    _ = ∏ i ∈ range r, f i := by
      symm
      apply prod_subset subset_union_right
      intro i _ hi
      have hir := not_lt.mp (mt mem_range.mpr hi)
      by_cases hik : i < k
      · simp [f,h i hir hik]
      simp [f,prefixInput,not_lt.mpr hir,hik]
    _ = _ := by
      rw [index,← prod_pow_eq_pow_sum]
      apply prod_congr rfl
      intro i hi
      simp only [f,prefixInput,mem_range.mp hi,ite_true,← pow_mul,mul_assoc,mul_comm]

/-- A single integer evaluation implements the initial section of the mask test. -/
theorem prefix_eval (e : Ex) {base k r b : ℕ} (hr : r ≤ k) (hp : 0 < base)
    (hb : ∀ i < k, MvPolynomial.degreeOf i e.poly < base) :
    e.packed (e.sectionAt base k 0 (base ^ r)) (fun d => index base k d - 0) b =
      e.eval (prefixInput base k r b) := by
  rw [poly_eval,packed,sectionAt,sum_filter]
  apply sum_congr rfl
  intro d hd
  rw [prefix_prod d hr (fun i hi => (MvPolynomial.monomial_le_degreeOf i hd).trans_lt (hb i hi)) hp]
  simp [mul_ite]

end LeanTheory.Certificates.KronExpr.Ex
