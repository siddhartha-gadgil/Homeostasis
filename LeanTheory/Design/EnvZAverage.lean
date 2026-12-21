/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZPhase
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # Averaging a frequency inequality on a finite span

Only the compression of differentiation to the span of the signals is needed.
Integration by parts makes that compression skew symmetric.
-/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Phase

open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Real pairing recovered from coordinates in any orthonormal basis. -/
theorem sum_pair {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) (x y : E) :
    ∑ i, pair (b.repr x i) (b.repr y i) = (⟪y, x⟫_ℂ).re := by
  rw [← b.sum_inner_mul_inner y x, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← inner_conj_symm (𝕜 := ℂ) y (b i)]
  simp only [pair, b.repr_apply_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Pairing estimate for exact derivative rows after compression.
The operator δ need only satisfy the integration by parts identity. -/
theorem averaged [FiniteDimensional ℂ E] (δ : E →ₗ[ℂ] E)
    (skew : ∀ y z, ⟪δ y, z⟫_ℂ = -⟪y, δ z⟫_ℂ)
    (C D F g v U J O r : ℝ)
    (hc : 0 < C) (hd : 0 < D) (hf : 0 < F) (hg : 0 < g)
    (hv : 0 < v) (hu : 0 < U) (hj : 0 < J) (ho : 0 ≤ O) (hr : 0 ≤ r)
    (x t w c u : E)
    (ht : δ t + ((C : ℂ) + D + F) • t = -(C : ℂ) • (x + w))
    (hw : δ w = (F : ℂ) • t - (J : ℂ) • c)
    (hcc : δ c + ((g : ℂ) + v + U + J) • c = (g : ℂ) • w - (v : ℂ) • u)
    (huu : δ u = (J : ℂ) • c - (O : ℂ) • (x + (r : ℂ) • δ x)) :
    (⟪x, x⟫_ℂ).re / 2 ≤ (⟪x, x - u⟫_ℂ).re := by
  let H := -Complex.I • δ
  have sym : H.IsSymmetric := by
    intro y z
    simp [H, inner_smul_left, inner_smul_right, skew]
  let b := sym.eigenvectorBasis rfl
  rw [← sum_pair b x x, ← sum_pair b (x - u) x, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  let ω := sym.eigenvalues rfl i
  let s := (ω : ℂ) * Complex.I
  have hδ (z : E) : b.repr (δ z) i = s * b.repr z i := by
    have he : b.repr (H z) i = (ω : ℂ) * b.repr z i :=
      sym.eigenvectorBasis_apply_self_apply rfl z i
    rw [show δ z = Complex.I • H z by simp [H, smul_smul], map_smul,
      PiLp.smul_apply, smul_eq_mul, he]
    unfold s
    ring
  rw [map_sub, PiLp.sub_apply, show pair (b.repr x i) (b.repr x i) =
    Complex.normSq (b.repr x i) by rw [pair, Complex.normSq_apply]]
  have ht' := congrArg (fun z => b.repr z i) ht
  have hw' := congrArg (fun z => b.repr z i) hw
  have hc' := congrArg (fun z => b.repr z i) hcc
  have hu' := congrArg (fun z => b.repr z i) huu
  simp only [map_add, map_sub, map_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, hδ] at ht' hw' hc' hu'
  apply dissipation C D F g v U J O r ω hc hd hf hg hv hu hj ho hr
    _ (b.repr t i) (b.repr w i) (b.repr c i)
  · rw [add_mul]
    exact ht'
  · exact hw'
  · rw [add_mul]
    exact hc'
  · unfold s at hu'
    linear_combination hu'

/-- The derivative may take values outside the finite signal space K.
No invariance under the derivative or completeness of the ambient space is needed. -/
theorem projected (K : Submodule ℂ E) [FiniteDimensional ℂ K] (L : K →ₗ[ℂ] E)
    (skew : ∀ y z : K, ⟪L y, (z : E)⟫_ℂ = -⟪(y : E), L z⟫_ℂ)
    (C D F g v U J O r : ℝ)
    (hc : 0 < C) (hd : 0 < D) (hf : 0 < F) (hg : 0 < g)
    (hv : 0 < v) (hu : 0 < U) (hj : 0 < J) (ho : 0 ≤ O) (hr : 0 ≤ r)
    (x t w c u : K)
    (ht : L t + ((C : ℂ) + D + F) • (t : E) = -(C : ℂ) • ((x : E) + w))
    (hw : L w = (F : ℂ) • (t : E) - (J : ℂ) • (c : E))
    (hcc : L c + ((g : ℂ) + v + U + J) • (c : E) = (g : ℂ) • (w : E) - (v : ℂ) • (u : E))
    (huu : L u = (J : ℂ) • (c : E) - (O : ℂ) • ((x : E) + (r : ℂ) • L x)) :
    (⟪(x : E), (x : E)⟫_ℂ).re / 2 ≤ (⟪(x : E), (x : E) - u⟫_ℂ).re := by
  let δ := K.orthogonalProjectionOnto.toLinearMap.comp L
  have hδ : ∀ y z, ⟪δ y, z⟫_ℂ = -⟪y, δ z⟫_ℂ := by
    intro y z
    simp only [δ, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, skew]
  apply averaged δ hδ C D F g v U J O r hc hd hf hg hv hu hj ho hr x t w c u
  · simpa [δ] using congrArg K.orthogonalProjectionOnto ht
  · simpa [δ] using congrArg K.orthogonalProjectionOnto hw
  · simpa [δ] using congrArg K.orthogonalProjectionOnto hcc
  · simpa [δ] using congrArg K.orthogonalProjectionOnto huu

end LeanTheory.CRN.Design.Phase
