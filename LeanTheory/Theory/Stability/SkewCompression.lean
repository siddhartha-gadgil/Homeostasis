/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Skew compression with endpoint corrections
Pairwise integration by parts is sufficient to construct a skew operator
on a finite span, even for linearly dependent data.
-/

@[expose] public section
noncomputable section
namespace LeanTheory.SkewCompression

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : Type*} [Finite ι]

/-- A skew pairing table determines a skew operator on the span. -/
theorem compress (x d : ι → E)
    (h : ∀ i j, ⟪d i, x j⟫_ℂ = -⟪x i, d j⟫_ℂ) :
    let K := Submodule.span ℂ (Set.range x)
    letI : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    ∃ D : K →ₗ[ℂ] K, (∀ y z, ⟪D y, z⟫_ℂ = -⟪y, D z⟫_ℂ) ∧
      ∀ i, D ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩ =
        K.orthogonalProjectionOnto (d i) := by
  intro K
  let : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let X := fun i => (⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩ : K)
  let P := K.orthogonalProjectionOnto
  have repr (y : E) (hy : y ∈ K) : ∃ v : E, ∀ i, ⟪v, x i⟫_ℂ = -⟪y, d i⟫_ℂ := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact ⟨d j, h j⟩
    | zero => exact ⟨0, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨u, hu⟩ := hy
      obtain ⟨v, hv⟩ := hz
      exact ⟨u + v, fun i => by rw [inner_add_left, inner_add_left, hu, hv]; ring⟩
    | smul a y _ hy =>
      obtain ⟨u, hu⟩ := hy
      exact ⟨a • u, fun i => by rw [inner_smul_left, inner_smul_left, hu, mul_neg]⟩
  have uniq (v w : K) (hv : ∀ i, ⟪v, X i⟫_ℂ = ⟪w, X i⟫_ℂ) : v = w := by
    have he (y : E) (hy : y ∈ K) : ⟪(v : E) - w, y⟫_ℂ = 0 := by
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        rw [inner_sub_left]
        exact sub_eq_zero.mpr (hv i)
      | zero => simp
      | add y z _ _ hy hz => rw [inner_add_right, hy, hz, add_zero]
      | smul a y _ hy => rw [inner_smul_right, hy, mul_zero]
    exact Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp
      (he _ (K.sub_mem v.property w.property))))
  choose F hf using fun y : K => repr y y.property
  have he (y : K) (i : ι) : ⟪P (F y), X i⟫_ℂ = -⟪y, P (d i)⟫_ℂ := by
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact hf y i
  let D : K →ₗ[ℂ] K :=
    { toFun := fun y => P (F y)
      map_add' := by
        intro y z
        apply uniq
        intro i
        rw [he, inner_add_left, inner_add_left, he, he]
        ring
      map_smul' := by
        intro a y
        apply uniq
        intro i
        rw [he, inner_smul_left, inner_smul_left, he, RingHom.id_apply, mul_neg] }
  have hD (i : ι) : D (X i) = P (d i) := by
    apply uniq
    intro j
    change ⟪P (F (X i)), X j⟫_ℂ = _
    rw [he, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    exact (h i j).symm
  refine ⟨D, ?_, hD⟩
  intro y z
  suffices ∀ v (hv : v ∈ K), ⟪D y, (⟨v, hv⟩ : K)⟫_ℂ = -⟪y, D ⟨v, hv⟩⟫_ℂ from
    this z z.property
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    change ⟪D y, X i⟫_ℂ = -⟪y, D (X i)⟫_ℂ
    rw [hD]
    exact he y i
  | zero => change ⟪D y, 0⟫_ℂ = -⟪y, D 0⟫_ℂ; simp
  | add v w hv hw h₁ h₂ =>
    change ⟪D y, (⟨v, hv⟩ : K) + ⟨w, hw⟩⟫_ℂ = -⟪y, D (⟨v, hv⟩ + ⟨w, hw⟩)⟫_ℂ
    rw [inner_add_right, h₁, h₂, map_add, inner_add_right]
    ring
  | smul a v hv h₁ =>
    change ⟪D y, a • (⟨v, hv⟩ : K)⟫_ℂ = -⟪y, D (a • ⟨v, hv⟩)⟫_ℂ
    rw [inner_smul_right, h₁, map_smul, inner_smul_right, mul_neg]


/-- A signal together with two boundary values. -/
abbrev Extended (H : Type*) := WithLp 2 (H × WithLp 2 (ℂ × ℂ))

/-- Attach the two boundary coordinates to an interior vector. -/
def attach (v : E) (a b : ℂ) : Extended E :=
  WithLp.toLp 2 (v, WithLp.toLp 2 (a, b))

omit [InnerProductSpace ℂ E] in
/-- The endpoint cost is independent of interval length for bounded data. -/
theorem attach_sq (v : E) (a b : ℂ) :
    ‖attach v a b‖ ^ 2 = ‖v‖ ^ 2 + (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  simp only [attach, WithLp.prod_norm_sq_eq_of_L2]
  rfl

omit [Finite ι] in
/-- Half the incoming trace and minus half the outgoing trace cancel
the boundary form in integration by parts. -/
theorem corrected (x d : ι → E) (a b : ι → ℂ)
    (h : ∀ i j, ⟪d i, x j⟫_ℂ + ⟪x i, d j⟫_ℂ =
      ⟪b i, b j⟫_ℂ - ⟪a i, a j⟫_ℂ) :
    ∀ i j, ⟪attach (d i) (a i / 2) (-b i / 2), attach (x j) (a j) (b j)⟫_ℂ =
      -⟪attach (x i) (a i) (b i), attach (d j) (a j / 2) (-b j / 2)⟫_ℂ := by
  intro i j
  have hh := h i j
  simp [attach, WithLp.prod_inner_apply, RCLike.inner_apply, map_ofNat] at hh ⊢
  linear_combination hh

end LeanTheory.SkewCompression
