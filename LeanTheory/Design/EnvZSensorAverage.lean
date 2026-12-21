/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZSensorResidual
public import LeanTheory.Theory.Stability.SkewCompression

/-! # Integrated two-input gain with arbitrary additive errors -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Summing modewise norm inequalities by Cauchy-Schwarz avoids
any loss in the coefficients of the two input signals. -/
theorem sum_gain {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℂ E)
    (x a b : E) (r : Fin 6 → E) (C M : ℝ) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (h : ∀ i, ‖B.repr x i‖ ≤ C * (‖B.repr a i‖ + ‖B.repr b i‖) +
      M * ‖fun j => B.repr (r j) i‖) :
    ‖x‖ ≤ C * (‖a‖ + ‖b‖) + M * ∑ j, ‖r j‖ := by
  have parse (y : E) : ∑ i, ‖B.repr y i‖ ^ 2 = ‖y‖ ^ 2 := by
    simp only [B.repr_apply_apply,B.sum_sq_norm_inner_right]
  have cs (y : E) : ∑ i, ‖B.repr x i‖ * ‖B.repr y i‖ ≤ ‖x‖ * ‖y‖ := by
    simpa only [parse,Real.sqrt_sq (norm_nonneg _)] using Real.sum_mul_le_sqrt_mul_sqrt
      Finset.univ (fun i => ‖B.repr x i‖) (fun i => ‖B.repr y i‖)
  by_cases hx : x = 0
  · rw [hx,norm_zero]
    positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  rw [← sq,← parse]
  have hs : ∑ i, ‖B.repr x i‖ ^ 2 ≤
      ∑ i, (C * (‖B.repr x i‖ * ‖B.repr a i‖ + ‖B.repr x i‖ * ‖B.repr b i‖) +
        M * ∑ j, ‖B.repr x i‖ * ‖B.repr (r j) i‖) := by
    apply Finset.sum_le_sum
    intro i _
    have hr : ‖fun j => B.repr (r j) i‖ ≤ ∑ j, ‖B.repr (r j) i‖ := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro j
      exact Finset.single_le_sum (f := fun j => ‖B.repr (r j) i‖)
        (fun j _ => norm_nonneg _) (Finset.mem_univ j)
    rw [← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left ((h i).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr hm))) (norm_nonneg (B.repr x i))]
  apply hs.trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_add_distrib,Finset.sum_comm]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => cs (r j))
  rw [← Finset.mul_sum] at hsum
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (cs a) (cs b)) hc,
    mul_le_mul_of_nonneg_left hsum hm]


/-- The six equations tested by an arbitrary linear functional, with
the additive remainder placed on the right. -/
def Tested (k : Chain) (m : ℝ) (w : Fin 6 → ℝ) (x d : Fin 6 → E) (a b : E)
    (r : Fin 6 → E) : Prop :=
  ∀ L : E →ₗ[ℂ] ℂ, mass (fun i => L (x i)) = 0 ∧
    balance k m (fun i => L (x i)) - forcing k w (L a) (L b) +
      (fun i => L (d i)) = (fun i => L (r i))

universe u

/-- The integrated bound requires only skew pairings between the six
sensor signals and their derivatives. Inputs need no derivatives. -/
theorem gram_gain {k : Chain} {m c : ℝ} {w : Fin 6 → ℝ}
    (hm : 0 ≤ m) (hw : Weights k m w) (hc : 1.011 < c) (j : Fin 6) :
    ∃ M : ℝ, 0 < M ∧
    ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (x d : Fin 6 → H) (a b : H) (r : Fin 6 → H),
      (∀ i l, ⟪d i,x l⟫_ℂ = -⟪x i,d l⟫_ℂ) →
      Tested k m w x d a b r →
      ‖x j‖ ≤ c * w j * (‖a‖ + ‖b‖) + M * ∑ i, ‖r i‖ := by
  obtain ⟨M,hM,h⟩ := robust_gain hm hw hc j
  refine ⟨M,hM,?_⟩
  intro H _ _ x d a b r hsk ht
  let K := Submodule.span ℂ (Set.range x)
  let _ : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  obtain ⟨δ,skew,hd⟩ := SkewCompression.compress x d hsk
  let P := K.orthogonalProjectionOnto
  let X := fun i => (⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩ : K)
  have hp (i : Fin 6) : P (x i) = X i :=
    K.orthogonalProjectionOnto_mem_subspace_eq_self (X i)
  change ∀ i, δ (X i) = P (d i) at hd
  let A := -Complex.I • δ
  have sym : A.IsSymmetric := by
    intro y z
    simp [A,inner_smul_left,inner_smul_right,skew]
  let B := sym.eigenvectorBasis rfl
  have hcw := mul_nonneg (show 0 ≤ c by linarith) (hw.pos j).le
  have le (y : H) : ‖P y‖ ≤ ‖y‖ := K.norm_orthogonalProjectionOnto_apply_le y
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (le a) (le b)) hcw)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => le (r i)) hM.le))
  apply sum_gain B (X j) (P a) (P b) (fun i => P (r i)) _ _ hcw hM.le
  intro i
  let ω := sym.eigenvalues rfl i
  have hδ (y : K) : B.repr (δ y) i = (ω : ℂ) * Complex.I * B.repr y i := by
    have hh : B.repr (A y) i = (ω : ℂ) * B.repr y i :=
      sym.eigenvectorBasis_apply_self_apply rfl y i
    rw [show δ y = Complex.I • A y by simp [A, smul_smul], map_smul,
      PiLp.smul_apply, smul_eq_mul, hh]
    ring
  let L : H →ₗ[ℂ] ℂ :=
    { toFun := fun y => B.repr (P y) i
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  obtain ⟨h₀,h₁⟩ := ht L
  simp only [L,LinearMap.coe_mk,AddHom.coe_mk,hp,← hd,hδ] at h₀ h₁
  let z : Mode := (fun l => B.repr (X l) i,B.repr (P a) i,B.repr (P b) i)
  have he : errors k w m (1, ω) z = (fun l => B.repr (P (r l)) i) := by
    simpa only [errors,z,Complex.ofReal_one,one_smul] using! h₁
  have hg := h ω z h₀
  rw [he,mul_right_comm c] at hg
  exact hg

end LeanTheory.CRN.Design.Sensor
