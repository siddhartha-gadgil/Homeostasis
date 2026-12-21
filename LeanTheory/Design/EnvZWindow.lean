/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZPerturbation
public import LeanTheory.Theory.Stability.SkewCompression

/-! # Phase estimate with boundary traces
The finite-window inequality charges a quadratic form at each end.
-/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Phase
open scoped InnerProductSpace
open LeanTheory.SkewCompression

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Signed margin after charging the four derivative residuals. -/
def margin (C D F g v U J O r ε M : ℝ) (x d : Fin 5 → E) : ℝ :=
  (⟪x 0, x 0 - x 4⟫_ℂ).re + M * (
    ‖d 1 + (((C : ℂ) + D + F) • x 1 + (C : ℂ) • (x 0 + x 2))‖ ^ 2 +
    ‖d 2 - ((F : ℂ) • x 1 - (J : ℂ) • x 3)‖ ^ 2 +
    ‖d 3 + (((g : ℂ) + v + U + J) • x 3 - (g : ℂ) • x 2 + (v : ℂ) • x 4)‖ ^ 2 +
    ‖d 4 + ((O : ℂ) * r) • d 0 - ((J : ℂ) • x 3 - (O : ℂ) • x 0)‖ ^ 2) -
    (ε * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 + ‖x 3‖ ^ 2 + ‖x 4‖ ^ 2) + ‖x 0‖ ^ 2 / 4)

/-- Only pairwise skew identities are needed. -/
theorem gram_margin (C D F g v U J O r : ℝ)
    (hc : 0 < C) (hd : 0 < D) (hf : 0 < F) (hg : 0 < g)
    (hv : 0 < v) (hu : 0 < U) (hj : 0 < J) (ho : 0 ≤ O) (hr : 0 ≤ r) :
    ∃ ε M : ℝ, 0 < ε ∧ 0 < M ∧
    ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (x d : Fin 5 → H), (∀ i j, ⟪d i, x j⟫_ℂ = -⟪x i, d j⟫_ℂ) →
      0 ≤ margin C D F g v U J O r ε M x d := by
  obtain ⟨ε,M,he,hm,h⟩ := averaged_errors.{u} C D F g v U J O r hc hd hf hg hv hu hj ho hr
  refine ⟨ε,M,he,hm,?_⟩
  intro H _ _ x d skew
  let K := Submodule.span ℂ (Set.range x)
  let _ : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  obtain ⟨δ, hs, hx⟩ := compress x d skew
  let X := fun i => (⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩ : K)
  let P := K.orthogonalProjectionOnto
  have hp (i : Fin 5) : P (x i) = X i :=
    K.orthogonalProjectionOnto_mem_subspace_eq_self (X i)
  have hh := h δ hs (X 0) (X 1) (X 2) (X 3) (X 4) _ _ _ _ rfl rfl rfl rfl
  change ∀ i, δ (X i) = P (d i) at hx
  simp only [map_add, map_smul, hx] at hh
  unfold margin
  apply sub_nonneg.mpr
  refine hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hm.le))
  have le (y : H) : ‖P y‖ ^ 2 ≤ ‖y‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (K.norm_orthogonalProjectionOnto_apply_le y) _
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_ <;>
    simp only [← hp, ← map_smul, ← map_add, ← map_sub] <;> apply le


/-- The margin splits exactly on an orthogonal sum with two traces. -/
theorem margin_attach (C D F g v U J O r ε M : ℝ) (x d : Fin 5 → E)
    (a b p q : Fin 5 → ℂ) :
    margin C D F g v U J O r ε M (fun i => attach (x i) (a i) (b i))
      (fun i => attach (d i) (p i) (q i)) =
    margin C D F g v U J O r ε M x d +
      margin C D F g v U J O r ε M a p + margin C D F g v U J O r ε M b q := by
  have add (x y : E) (a b p q : ℂ) :
      attach x a b + attach y p q = attach (x + y) (a + p) (b + q) := rfl
  have sub (x y : E) (a b p q : ℂ) :
      attach x a b - attach y p q = attach (x - y) (a - p) (b - q) := rfl
  have sm (k : ℂ) (x : E) (a b : ℂ) :
      k • attach x a b = attach (k • x) (k • a) (k • b) := rfl
  have pair (x y : E) (a b p q : ℂ) :
      ⟪attach x a b, attach y p q⟫_ℂ = ⟪x,y⟫_ℂ + (⟪a,p⟫_ℂ + ⟪b,q⟫_ℂ) := rfl
  simp only [margin, add, sub, sm, pair, attach_sq, Complex.add_re]
  ring

/-- Finite-window coercivity with a quadratic cost at each endpoint. -/
theorem window_margin (C D F g v U J O r : ℝ)
    (hc : 0 < C) (hd : 0 < D) (hf : 0 < F) (hg : 0 < g)
    (hv : 0 < v) (hu : 0 < U) (hj : 0 < J) (ho : 0 ≤ O) (hr : 0 ≤ r) :
    ∃ ε M : ℝ, 0 < ε ∧ 0 < M ∧
    ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (x d : Fin 5 → H) (a b : Fin 5 → ℂ),
      (∀ i j, ⟪d i, x j⟫_ℂ + ⟪x i, d j⟫_ℂ =
        ⟪b i, b j⟫_ℂ - ⟪a i, a j⟫_ℂ) →
      0 ≤ margin C D F g v U J O r ε M x d +
        margin C D F g v U J O r ε M a (fun i => a i / 2) +
        margin C D F g v U J O r ε M b (fun i => -b i / 2) := by
  obtain ⟨ε,M,he,hm,h⟩ := gram_margin.{u} C D F g v U J O r hc hd hf hg hv hu hj ho hr
  refine ⟨ε,M,he,hm,?_⟩
  intro H _ _ x d a b hparts
  rw [← margin_attach]
  exact h _ _ (corrected x d a b hparts)

end LeanTheory.CRN.Design.Phase
