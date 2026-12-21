/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module

/-! # Shared inputs to a scalar dissipative balance

A single norm estimate on one pair of signals gives a linear contraction
up to the same additive error. The associated firmly nonexpansive map
controls the joint cost of both outputs.
-/

@[expose] public section
noncomputable section
namespace LeanTheory.SharedInput

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Rank-one realization of a norm estimate with an additive error. -/
theorem realize (x y : E) (B : ℝ) (hb : 0 ≤ B) (h : ‖y‖ ≤ ‖x‖ + B) :
    ∃ D : E →ₗ[ℝ] E, (∀ z, ‖D z‖ ≤ ‖z‖) ∧ ‖y - D x‖ ≤ B := by
  by_cases hx : x = 0
  · subst x
    exact ⟨0,by simp,by simpa using h⟩
  have hp := norm_pos_iff.mpr hx
  let a := max ‖x‖ ‖y‖
  have ha : 0 < a := hp.trans_le (le_max_left _ _)
  let D : E →ₗ[ℝ] E :=
    { toFun := fun z => (⟪x,z⟫ / (‖x‖ * a)) • y
      map_add' := by intros; rw [inner_add_right,add_div,add_smul]
      map_smul' := by
        intro r z
        rw [inner_smul_right,RingHom.id_apply,smul_smul,mul_div_assoc] }
  refine ⟨D,?_,?_⟩
  · intro z
    change ‖(⟪x,z⟫ / (‖x‖ * a)) • y‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (mul_pos hp ha),
      div_mul_eq_mul_div,div_le_iff₀ (mul_pos hp ha)]
    have hh := mul_le_mul (abs_real_inner_le_norm x z) (show ‖y‖ ≤ a from le_max_right _ _)
      (norm_nonneg _) (by positivity)
    linarith only [hh]
  · change ‖y - (⟪x,x⟫ / (‖x‖ * a)) • y‖ ≤ _
    rw [real_inner_self_eq_norm_sq,show ‖x‖ ^ 2 / (‖x‖ * a) = ‖x‖ / a by field_simp,
      ← one_smul ℝ y,smul_smul,mul_one,← sub_smul,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ((div_le_one ha).mpr (le_max_left _ _)))]
    rcases le_total ‖x‖ ‖y‖ with hxy | hyx
    · have hy := hp.trans_le hxy
      rw [show a = ‖y‖ from max_eq_right hxy,sub_mul,div_mul_cancel₀ _ hy.ne']
      linarith
    · rw [show a = ‖x‖ from max_eq_left hyx,div_self hp.ne']
      linarith

/-- Half the difference of the identity and a contraction gives the
joint energy estimate for every coefficient between zero and one. -/
theorem split (D : E →ₗ[ℝ] E) (hd : ∀ z, ‖D z‖ ≤ ‖z‖)
    (x : E) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    let y := (t / 2) • (x - D x)
    ‖x - y‖ ^ 2 + ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  intro y
  have hh := pow_le_pow_left₀ (norm_nonneg _) (hd x) 2
  have he : ‖2 • y‖ ^ 2 ≤ 4 * ⟪x,y⟫ := by
    rw [two_smul,← two_smul ℝ,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ t / 2),
      real_inner_smul_right,inner_sub_right,real_inner_self_eq_norm_sq]
    have hl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu ht)
      (sq_nonneg ‖x - D x‖)
    linarith only [hl,mul_le_mul_of_nonneg_left hh ht,
      congrArg (fun a => t * a) (norm_sub_sq_real x (D x))]
  rw [two_smul,← two_smul ℝ,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
  rw [norm_sub_sq_real]
  linarith


/-- A scalar energy inequality induces a linear decomposition on the
whole signal space. The map can depend on the observation window. -/
theorem decompose (G W : E) (B : ℝ) (hb : 0 ≤ B)
    (h : ‖(2 : ℝ) • W + G‖ ≤ ‖G‖ + 2 * B) :
    ∃ F : E →ₗ[ℝ] E, ‖W + F G‖ ≤ B ∧
      ∀ (x : E) (t : ℝ), 0 ≤ t → t ≤ 1 →
        ‖x - t • F x‖ ^ 2 + ‖t • F x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  obtain ⟨D,hd,he⟩ := realize G _ _ (by positivity) h
  let F := (1 / 2 : ℝ) • (LinearMap.id - D)
  refine ⟨F,?_,?_⟩
  · have eq : (2 : ℝ) • W + G - D G = (2 : ℝ) • (W + F G) := by
      simp only [F,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply]
      module
    rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
    linarith
  · intro x t ht hu
    have eq : t • F x = (t / 2) • (x - D x) := by
      simp only [F,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply]
      module
    rw [eq]
    exact split D hd x t ht hu

/-- Cauchy-Schwarz with an arbitrary certified upper bound for the
Euclidean length of the coefficient pair. -/
theorem weighted (a b c d X Y : ℝ) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hc : a ^ 2 + b ^ 2 ≤ X ^ 2) (hd : c ^ 2 + d ^ 2 ≤ Y ^ 2) :
    a*c + b*d ≤ X*Y := by
  apply le_of_sq_le_sq _ (mul_nonneg hx hy)
  rw [mul_pow]
  linarith only [sq_nonneg (a*d-b*c),mul_le_mul hc hd
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)]

/-- Finite-window feedback bound. The first input A is shared and its
two output norms are charged jointly. The remaining terms use the
separate gains of the two branches. -/
theorem feedback (L M A P W : E) (u v j a b N B : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v ≤ 1) (hj : v ≤ j)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 ≤ N) (hN : a ^ 2 + b ^ 2 ≤ N ^ 2)
    (hB : 0 ≤ B)
    (h : ‖(2 : ℝ) • W + (u • (L + A) + v • (M + P))‖ ≤
      ‖u • (L + A) + v • (M + P)‖ + 2 * B) :
    a * ‖W + L + A‖ + b * ‖W + M + P‖ ≤
      a * (‖L‖ + j * (‖M - L‖ + ‖P‖)) +
      b * (‖M‖ + ‖P‖ + ‖M - L‖) + N * ‖A‖ + (a + b) * B := by
  let G := u • (L + A) + v • (M + P)
  obtain ⟨F,hf,hjoint⟩ := decompose G W B hB h
  have hle (x : E) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : ‖x - t • F x‖ ≤ ‖x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (hjoint x t ht ht')
  have hF (x : E) : ‖F x‖ ≤ ‖x‖ := by
    have hh := hjoint x 1 zero_le_one le_rfl
    rw [one_smul] at hh
    exact le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans hh) (norm_nonneg _)
  have hA := weighted a b ‖A - u • F A‖ ‖u • F A‖ N ‖A‖ hn (norm_nonneg _) hN
    (hjoint A u hu (by linarith))
  have hL : ‖W + L + A‖ ≤ B + ‖L‖ + j * (‖M - L‖ + ‖P‖) + ‖A - u • F A‖ := by
    rw [show W + L + A = W + F G + (L - (u+v) • F L) -
        v • F (M - L + P) + (A - u • F A) by
      simp only [G,map_add,map_sub,map_smul]; module]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add hf (hle L _ (add_nonneg hu hv) hs))) ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hv]
    exact (mul_le_mul_of_nonneg_left ((hF _).trans (norm_add_le _ _)) hv).trans
      (mul_le_mul_of_nonneg_right hj (by positivity))
  have hM : ‖W + M + P‖ ≤ B + ‖M‖ + ‖P‖ + ‖M - L‖ + ‖u • F A‖ := by
    rw [show W + M + P = W + F G + (M - (u+v) • F M) +
        (P - v • F P) + u • F (M - L) - u • F A by
      simp only [G,map_add,map_sub,map_smul]; module]
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add hf (hle M _ (add_nonneg hu hv) hs)))
        (hle P _ hv (by linarith)))
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hu]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith : u ≤ 1)).trans (hF _)
  linarith only [mul_le_mul_of_nonneg_left hL ha,mul_le_mul_of_nonneg_left hM hb,hA]

end LeanTheory.SharedInput
