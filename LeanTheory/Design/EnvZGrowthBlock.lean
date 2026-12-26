/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZGrowthJacobian
public import LeanTheory.Design.EnvZStabilityAll
public import LeanTheory.Design.EnvZFlow

/-! # Fixed-total Jacobian and the two dilution eigenvalues -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Growth.Jacobian

open Matrix ReactionNetwork Set Phase

variable (k : Fin 11 → ℝ) (m : ℝ) (x : Fin 8 → ℝ)

/-- Recover the missing free species by imposing zero change in both totals. -/
def restore : Matrix (Fin 8) (Fin 6) ℝ :=
  !![1, 0, 0, 0, 0, 0;
    -1, -1, -1, -1, 0, -1;
     0, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, -1, -1, -1;
     0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 1]

/-- Retain the six coordinates a, t, p, c, y, h. -/
def keep : Matrix (Fin 6) (Fin 8) ℝ :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1]

/-- The restricted kinetic matrix before subtracting dilution. -/
def kinetic : Matrix (Fin 6) (Fin 6) ℝ :=
  !![-k 0 - k 8*x 6 - k 1, -k 1, -k 1, -k 1, -k 8*x 0, k 9 + k 10 - k 1;
     -k 2, -k 2 - k 3 - k 4, -k 2, -k 2, 0, -k 2;
     0, k 4, -k 5*x 4, k 5*x 3 + k 6, k 5*x 3, k 5*x 3;
     0, 0, k 5*x 4, -k 5*x 3 - k 6 - k 7, -k 5*x 3, -k 5*x 3;
     -k 8*x 6, 0, 0, k 7, -k 8*x 0, k 9;
     k 8*x 6, 0, 0, 0, k 8*x 0, -k 9 - k 10]

/-- The six-dimensional Jacobian in the growth stability certificate. -/
def block := kinetic k x - scalar (Fin 6) m

/-- The full Jacobian including losses in all eight coordinates. -/
def full := envzNet.massActionJacobian k x - scalar (Fin 8) m

theorem fixed_projection {u : Fin 8 → ℝ} (hu : envzCons u = 0) :
    restore *ᵥ (keep *ᵥ u) = u := by
  have h₁ : u 0 + u 1 + u 2 + u 3 + u 5 + u 7 = 0 := congrFun hu 0
  have h₂ : u 4 + u 5 + u 6 + u 7 = 0 := congrFun hu 1
  funext i
  fin_cases i <;> simp [restore,keep,mulVec,dotProduct,Fin.sum_univ_succ] <;> linarith

/-- Before dilution, the image is contained in the fixed-total tangent space. -/
theorem factor :
    restore * (keep * envzNet.massActionJacobian k x) = envzNet.massActionJacobian k x := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec,← mulVec_mulVec]
  apply fixed_projection
  obtain ⟨h₁,h₂⟩ := envz_cons_of_mem
    (envzNet.massActionJacobian_mulVec_mem k x (Pi.single i 1))
  funext j
  fin_cases j
  · exact h₁
  · exact h₂

/-- Direct reduction of the mass-action Jacobian at an arbitrary state. -/
theorem kinetic_eq : keep * envzNet.massActionJacobian k x * restore = kinetic k x := by
  rw [envz_jacobian]
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec,← mulVec_mulVec]
  generalize (Pi.single i 1 : Fin 6 → ℝ) = v
  funext j
  fin_cases j <;> simp [keep,restore,kinetic,mulVec,dotProduct,Fin.sum_univ_succ] <;>
    ring_nf
  simp

/-- The two total directions supply the two additional dilution roots. -/
theorem full_charpoly :
    (full k m x).charpoly = (Polynomial.X + Polynomial.C m)^2 * (block k m x).charpoly := by
  have h := Matrix.charpoly_mul_comm_of_le restore (keep * envzNet.massActionJacobian k x)
    (by simp)
  rw [factor,kinetic_eq] at h
  simp only [Fintype.card_fin, Nat.reduceSub] at h
  rw [full,block,charpoly_sub_scalar,charpoly_sub_scalar,h,Polynomial.mul_comp,
    Polynomial.pow_comp,Polynomial.X_comp]

/-- Complex evaluation of the characteristic polynomial factors as well. -/
theorem full_det (z : ℂ) :
    (z • 1 - toComplex (full k m x)).det =
      (z + m)^2 * (z • 1 - toComplex (block k m x)).det := by
  rw [smul_one_eq_diagonal,smul_one_eq_diagonal,← scalar_apply,← scalar_apply,
    ← eval_charpoly,← eval_charpoly,toComplex,toComplex,charpoly_map,charpoly_map,full_charpoly]
  simp

/-- A Hurwitz certificate on the six variables suffices for the full system at positive growth. -/
theorem full_hurwitz (hm : 0 < m) (h : IsHurwitz (block k m x)) :
    IsHurwitz (full k m x) := by
  rw [isHurwitz_iff_det] at h ⊢
  intro z hz
  rw [full_det] at hz
  rcases mul_eq_zero.mp hz with hz|hz
  · have he := congrArg Complex.re (eq_zero_of_pow_eq_zero hz)
    simp at he
    linarith
  exact h z hz

/-- Balanced synthesis contributes no derivative, and dilution subtracts the scalar matrix. -/
theorem velocity_derivative (E R : ℝ) :
    HasFDerivAt (velocity k m E R)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (full k m x))) x := by
  let v : Fin 8 → ℝ := ![0,E,0,0,R,0,0,0]
  have hd := (envzNet.hasFDerivAt_massActionField k x).add
    (((hasFDerivAt_id (𝕜 := ℝ) x).const_sub v).const_smul m)
  convert hd using 1
  · rfl
  ext u i
  simp [full,scalar_apply,← smul_one_eq_diagonal,sub_eq_add_neg]

/-- The nonlinear estimate applies to every trajectory, even off the equilibrium class. -/
theorem growing_local {E R : ℝ} (hm : 0 < m) (hx : Steady k m E R x)
    (h : IsHurwitz (block k m x)) :
    ∃ δ > 0, ∃ c > 0, ∃ K > 0, ∀ (u : ℝ → Fin 8 → ℝ) (T : ℝ),
      (∀ t ∈ Ico 0 T, HasDerivWithinAt u (velocity k m E R (u t)) (Ico 0 T) t) →
      ‖u 0 - x‖ < δ → ∀ t ∈ Ico 0 T,
        ‖u t - x‖ ^ 2 ≤ K * Real.exp (-c * t) * ‖u 0 - x‖ ^ 2 :=
  hurwitz_local_exp_stable (velocity_derivative k m x E R) (funext hx)
    (full_hurwitz k m x hm h)

/-- Without growth only perturbations conserving both totals are allowed. -/
theorem closed_local {E R : ℝ} (hx : Steady k 0 E R x)
    (h : IsHurwitz (block k 0 x)) :
    ∃ δ > 0, ∃ c > 0, ∃ K > 0, ∀ (u : ℝ → Fin 8 → ℝ) (T : ℝ),
      (∀ t ∈ Ico 0 T, HasDerivWithinAt u (velocity k 0 E R (u t)) (Ico 0 T) t) →
      (∀ t ∈ Ico 0 T, envzCons (u t) = envzCons x) →
      ‖u 0 - x‖ < δ → ∀ t ∈ Ico 0 T,
        ‖u t - x‖ ^ 2 ≤ K * Real.exp (-c * t) * ‖u 0 - x‖ ^ 2 := by
  have hJ : IsHurwitz (keep * full k 0 x * restore) := by
    simpa [full,block,kinetic_eq] using h
  obtain ⟨d,hd,c,hc,K,hK,hu⟩ := class_local_exp_stable
    (S := LinearMap.ker envzCons) (velocity_derivative k 0 x E R) (funext hx) hJ
    (fun _ he => fixed_projection (LinearMap.mem_ker.mp he))
  refine ⟨d,hd,c,hc,K,hK,fun u T hder ht => hu u T hder ?_⟩
  intro t hT
  rw [LinearMap.mem_ker,map_sub,ht t hT,sub_self]

end LeanTheory.CRN.Design.Growth.Jacobian
