/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZResidual

/-! # EnvZ derivative rows with residuals in an inner product space
The penalty and coercivity constants are independent of the dimension and the derivative.
-/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Phase
open scoped InnerProductSpace

universe u

/-- Sum the four residual penalties on the spectral basis of the compressed derivative. -/
theorem averaged_errors (C D F g v U J O r : ℝ)
    (hc : 0 < C) (hd : 0 < D) (hf : 0 < F) (hg : 0 < g)
    (hv : 0 < v) (hu : 0 < U) (hj : 0 < J) (ho : 0 ≤ O) (hr : 0 ≤ r) :
    ∃ ε M : ℝ, 0 < ε ∧ 0 < M ∧
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      (δ : E →ₗ[ℂ] E), (∀ y z, ⟪δ y, z⟫_ℂ = -⟪y, δ z⟫_ℂ) →
    ∀ x t w c u a b d e : E,
      δ t + (((C : ℂ) + D + F) • t + (C : ℂ) • (x + w)) = a →
      δ w - ((F : ℂ) • t - (J : ℂ) • c) = b →
      δ c + (((g : ℂ) + v + U + J) • c - (g : ℂ) • w + (v : ℂ) • u) = d →
      δ (u + ((O : ℂ) * r) • x) - ((J : ℂ) • c - (O : ℂ) • x) = e →
      ε * (‖x‖ ^ 2 + ‖t‖ ^ 2 + ‖w‖ ^ 2 + ‖c‖ ^ 2 + ‖u‖ ^ 2) + ‖x‖ ^ 2 / 4 ≤
        (⟪x, x - u⟫_ℂ).re + M * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖d‖ ^ 2 + ‖e‖ ^ 2) := by
  obtain ⟨ε, M, he, hm, h⟩ := energy_bound C D F g v U J O r hc hd hf hg hv hu hj ho hr
  refine ⟨ε, M, he, hm, ?_⟩
  intro E _ _ _ δ skew x t w c u a b d e ht hw hcc huu
  let H := -Complex.I • δ
  have sym : H.IsSymmetric := by
    intro y z
    simp [H, inner_smul_left, inner_smul_right, skew]
  let B := sym.eigenvectorBasis rfl
  have parse (y : E) : ‖y‖ ^ 2 = ∑ i, ‖B.repr y i‖ ^ 2 := by
    simp only [B.repr_apply_apply, B.sum_sq_norm_inner_right]
  rw [← sum_pair B (x - u) x]
  simp only [parse, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  let ω := sym.eigenvalues rfl i
  have hδ (z : E) : B.repr (δ z) i = (ω : ℂ) * Complex.I * B.repr z i := by
    have hh : B.repr (H z) i = (ω : ℂ) * B.repr z i :=
      sym.eigenvectorBasis_apply_self_apply rfl z i
    rw [show δ z = Complex.I • H z by simp [H, smul_smul], map_smul,
      PiLp.smul_apply, smul_eq_mul, hh]
    ring
  have hh := h ω (B.repr x i) (B.repr t i) (B.repr w i) (B.repr c i) (B.repr u i)
  rw [← ht, ← hw, ← hcc, ← huu]
  simp only [map_sub, map_add, map_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, hδ, rows, Complex.ofReal_one, one_mul] at hh ⊢
  rw [mul_add ((ω : ℂ) * Complex.I) (B.repr u i),
    mul_left_comm ((ω : ℂ) * Complex.I) ((O : ℂ) * r)] at hh
  exact hh


/-- Residuals can lie outside the span. Sufficiently small relative error
preserves a positive margin on all five signals, uniformly in the signal space. -/
theorem perturbation (C D F g v U J O r : ℝ)
    (hc : 0 < C) (hd : 0 < D) (hf : 0 < F) (hg : 0 < g)
    (hv : 0 < v) (hu : 0 < U) (hj : 0 < J) (ho : 0 ≤ O) (hr : 0 ≤ r) :
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      (K : Submodule ℂ E) [FiniteDimensional ℂ K] (L : K →ₗ[ℂ] E),
      (∀ y z : K, ⟪L y, (z : E)⟫_ℂ = -⟪(y : E), L z⟫_ℂ) →
    ∀ (x t w c u : K) (a b d e : E),
      L t + (((C : ℂ) + D + F) • (t : E) + (C : ℂ) • ((x : E) + w)) = a →
      L w - ((F : ℂ) • (t : E) - (J : ℂ) • (c : E)) = b →
      L c + (((g : ℂ) + v + U + J) • (c : E) - (g : ℂ) • (w : E) + (v : ℂ) • (u : E)) = d →
      L (u + ((O : ℂ) * r) • x) - ((J : ℂ) • (c : E) - (O : ℂ) • (x : E)) = e →
      let S := ‖x‖ ^ 2 + ‖t‖ ^ 2 + ‖w‖ ^ 2 + ‖c‖ ^ 2 + ‖u‖ ^ 2
      ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖d‖ ^ 2 + ‖e‖ ^ 2 ≤ η * S →
      ε * S + ‖x‖ ^ 2 / 4 ≤ (⟪(x : E), (x : E) - u⟫_ℂ).re := by
  obtain ⟨ε, M, he, hm, h⟩ := averaged_errors.{u} C D F g v U J O r hc hd hf hg hv hu hj ho hr
  refine ⟨ε / 2, ε / 2 / M, by positivity, by positivity, ?_⟩
  intro E _ _ K _ L skew x t w c u a b d e ht hw hcc huu S herr
  let P := K.orthogonalProjectionOnto
  let δ := P.toLinearMap.comp L
  have hδ : ∀ y z, ⟪δ y, z⟫_ℂ = -⟪y, δ z⟫_ℂ := by
    intro y z
    simp only [δ, P, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, skew]
  have hh := h δ hδ x t w c u (P a) (P b) (P d) (P e)
    (by simpa [δ, P] using congrArg P ht)
    (by simpa [δ, P] using congrArg P hw)
    (by simpa [δ, P] using congrArg P hcc)
    (by simpa only [δ, P, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      map_sub, map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      using congrArg P huu)
  have le (y : E) : ‖P y‖ ^ 2 ≤ ‖y‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (K.norm_orthogonalProjectionOnto_apply_le y) _
  have hle := (add_le_add (add_le_add (add_le_add (le a) (le b)) (le d)) (le e)).trans herr
  have hmul := mul_le_mul_of_nonneg_left hle hm.le
  rw [← mul_assoc, mul_div_cancel₀ _ hm.ne'] at hmul
  change ε / 2 * S + ‖x‖ ^ 2 / 4 ≤ (⟪x, x - u⟫_ℂ).re
  linarith only [hh, hmul]

/-- If V = u_actual + (O r + θ) x, use u = V - O r x in the rows.
The pairing for u_actual retains an eighth of the input energy. The same
margin also bounds the sum S of the five squared norms in terms of the input. -/
theorem recover {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x u actual : E) (ε S θ : ℝ) (he : 0 < ε) (hs : ‖u‖ ^ 2 ≤ S)
    (ht : -(1 / 8) ≤ θ) (hu : actual = u - (θ : ℂ) • x)
    (h : ε * S + ‖x‖ ^ 2 / 4 ≤ (⟪x, x - u⟫_ℂ).re) :
    ‖x‖ ^ 2 / 8 ≤ (⟪x, x - actual⟫_ℂ).re ∧
      S ≤ ((3 * ε / 2 + 1) / (ε ^ 2)) * ‖x‖ ^ 2 := by
  constructor
  · rw [hu, ← sub_add, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, zero_mul, sub_zero]
    have hn := (sq_nonneg ‖u‖).trans hs
    linarith only [h, mul_nonneg he.le hn, mul_le_mul_of_nonneg_right ht (sq_nonneg ‖x‖)]
  · have hh := h.trans ((Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le x u) (norm_nonneg x))))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hh he.le, sq_nonneg (ε * ‖u‖ - ‖x‖),
      mul_le_mul_of_nonneg_left hs (sq_nonneg ε)]

end LeanTheory.CRN.Design.Phase
