/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZGrowthForm
public import LeanTheory.Certificates.KronSlice

/-! # Verification by fixing the four removal exponents -/

@[expose] public section
namespace LeanTheory.CRN.Design.Growth.Jacobian

open LeanTheory.Certificates.KronExpr LeanTheory.Certificates.Kron2

/-- Check the block with fixed exponents of L, M, N and O. -/
def RemovalCheck (i j : Bool) (l m n o : ℕ) : Prop :=
  signMask 48 24 (((cornerForm i j).selectDegrees
    [(12,o),(11,n),(10,m),(9,l)]).eval (Ex.prefixInput 6 9 9 48)) = offs (2 ^ 47) 48 24

/-- A successful block check covers all coefficients with those four degrees. -/
theorem coeff_of_removal {i j : Bool} {d : ℕ →₀ ℕ}
    (hd : d ∈ (cornerForm i j).poly.support)
    (ht : RemovalCheck i j (d 9) (d 10) (d 11) (d 12)) :
    0 ≤ (cornerForm i j).poly.coeff d := by
  refine (cornerForm i j).coeff_of_slice (r := 9) (q := 24) (b := 48)
    [(12,d 12),(11,d 11),(10,d 10),(9,d 9)] (by norm_num) (by norm_num)
    (by norm_num) (corner_size i j) (corner_degrees i j).1 (corner_injective i j)
    ?_ ht d hd ?_
  · intro k hk hk'
    interval_cases k <;> simp
  · simp

/-- The first block and all nonzero removal degrees cover the whole support. -/
theorem corners_of_removal (t : ℕ → ℝ) (hp : ∀ n, n ≠ 13 → 0 < t n) (hm : 0 ≤ t 13)
    (first : ∀ i j, SectionChecked i j 0 (6 ^ 9) 24)
    (rest : ∀ i j, ∀ d ∈ (cornerForm i j).poly.support,
      0 < d 9 + d 10 + d 11 + d 12 → RemovalCheck i j (d 9) (d 10) (d 11) (d 12)) :
    cornerTests (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) (t 7)
      (t 8) (t 9) (t 10) (t 11) (t 12) (t 13) := by
  apply corners_of_form
  intro i j
  apply Ex.pos_of_coeff _ 13 _ (corner_witness i j) t hp hm
  intro d hd
  by_cases h : 0 < d 9 + d 10 + d 11 + d 12
  · exact coeff_of_removal hd (rest i j d hd h)
  obtain ⟨hw,ht⟩ := first i j
  apply (cornerForm i j).section_nonneg (b := 48) (by norm_num)
    (corner_size i j) (corner_injective i j) hw ht d
  refine Finset.mem_filter.mpr ⟨hd,Nat.zero_le _,?_⟩
  have hz (n : ℕ) (hn : n ∈ Finset.range 13) (hn' : n ∉ Finset.range 9) : d n = 0 := by
    simp only [Finset.mem_range,not_lt] at hn hn'
    interval_cases n <;> omega
  have he : Ex.index 6 13 d = Ex.index 6 9 d := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by norm_num))
    intro n hn hn'
    rw [hz n hn hn',zero_mul]
  rw [he,zero_add]
  exact Ex.index_lt fun n hn =>
    (MvPolynomial.monomial_le_degreeOf n hd).trans_lt ((corner_degrees i j).1 n (by omega))

/-- Each removal degree tuple fits one of 196 possibilities. The M and O
exponents can occur together in a single factor. -/
theorem removal_degrees (i j : Bool) {d : ℕ →₀ ℕ}
    (hd : d ∈ (cornerForm i j).poly.support) :
    d 9 + d 11 + max (d 10) (d 12) ≤ 5 := by
  have h₁ := Ex.three_degrees _ 9 11 10 d hd
  have h₂ := Ex.three_degrees _ 9 11 12 d hd
  have ht (k : ℕ) (hk : k = 10 ∨ k = 12) :
      ((cornerForm i j).box (fun a => ((if a = 9 then 1 else 0) +
        (if a = 11 then 1 else 0) + (if a = k then 1 else 0), 0))).1 ≤ 5 := by
    rcases hk with rfl|rfl <;> cases i <;> cases j <;> kernel_fact
  have ha := h₁.trans (ht 10 (.inl rfl))
  have hb := h₂.trans (ht 12 (.inr rfl))
  omega

/-- The four blocks of total removal degree one. -/
def LinearChecks : Prop :=
  ∀ i j, RemovalCheck i j 1 0 0 0 ∧ RemovalCheck i j 0 1 0 0 ∧
    RemovalCheck i j 0 0 1 0 ∧ RemovalCheck i j 0 0 0 1

/-- After the prefix and linear checks only higher removal degrees remain. -/
theorem corners_after_linear (t : ℕ → ℝ) (hp : ∀ n, n ≠ 13 → 0 < t n) (hm : 0 ≤ t 13)
    (first : ∀ i j, SectionChecked i j 0 (6 ^ 9) 24)
    (linear : LinearChecks)
    (rest : ∀ i j l m n o, 2 ≤ l + m + n + o → l + n + max m o ≤ 5 →
      RemovalCheck i j l m n o) :
    cornerTests (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) (t 7)
      (t 8) (t 9) (t 10) (t 11) (t 12) (t 13) := by
  apply corners_of_removal t hp hm first
  intro i j d hd h
  by_cases h₂ : 2 ≤ d 9 + d 10 + d 11 + d 12
  · exact rest i j _ _ _ _ h₂ (removal_degrees i j hd)
  obtain ⟨hl,hm',hn,ho⟩ := linear i j
  generalize d 9 = l, d 10 = m, d 11 = n, d 12 = o at h h₂ ⊢
  have cases' : (l,m,n,o) = (1,0,0,0) ∨ (l,m,n,o) = (0,1,0,0) ∨
      (l,m,n,o) = (0,0,1,0) ∨ (l,m,n,o) = (0,0,0,1) := by
    simp only [Prod.mk.injEq]
    omega
  simp only [Prod.mk.injEq] at cases'
  rcases cases' with h|h|h|h <;> obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  · exact hl
  · exact hm'
  · exact hn
  · exact ho

end LeanTheory.CRN.Design.Growth.Jacobian
