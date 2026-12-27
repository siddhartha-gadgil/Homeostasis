import VariationWeight
import Mathlib.Analysis.Normed.Module.HahnBanach

namespace GlobalEnvZ.Variation
open Set

variable {ι X : Type} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
abbrev Covector (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] := X →L[ℝ] ℝ

theorem dual_small [FiniteDimensional ℝ X]
    (T : (ι → X) → (ι → X)) (D : (ι → Covector X) →ₗ[ℝ] (ι → Covector X))
    (dual : ∀ z v, ∑ i, (D z i) (v i) = ∑ i, z i (T v i))
    {b : ℝ} (hb : 0 < b) (v : ι → X)
    (small : ∑ i, ‖T v i‖ < b * ∑ i, ‖v i‖) :
    ∃ z, ‖z‖ = 1 ∧ ‖D z‖ < b := by
  by_contra! h
  have lower (x : ι → Covector X) : b * ‖x‖ ≤ ‖D x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    have p := norm_pos_iff.mpr hx
    have u := h (‖x‖⁻¹ • x) (by simp [norm_smul,p.ne'])
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),
      le_inv_mul_iff₀ p,mul_comm] at u
    exact u
  have onto : Function.Surjective D := by
    rw [← LinearMap.injective_iff_surjective,← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    by_contra ne
    have := (mul_pos hb (norm_pos_iff.mpr ne)).trans_le (lower x)
    simp [hx] at this
  choose g hg using fun i => exists_dual_vector'' ℝ (v i)
  obtain ⟨z,hz⟩ := onto (b • g)
  have norm : ‖z‖ ≤ 1 := by
    have eg : ‖g‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => (hg i).1)
    have u := lower z
    rw [hz,norm_smul,Real.norm_eq_abs,abs_of_pos hb] at u
    exact (le_of_mul_le_mul_left u hb).trans eg
  apply small.not_ge
  calc
    _ = ∑ i, D z i (v i) := by simp [hz,Finset.mul_sum,fun i => (hg i).2]
    _ = _ := dual z v
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      exact (le_abs_self _).trans (((z i).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm z i).trans norm)))

#print axioms dual_small

/-- Uniform transfer from a near kernel in the maximum norm to one in the sum norm
for cyclic equations with a neighbouring block of norm at most one. -/
theorem sum_small [Nonempty ι]
    (σ : Equiv.Perm ι) (T : (ι → X) → (ι → X))
    (band : ∀ (w : ι → ℝ) v i, ‖T (fun j => w j • v j) i - w i • T v i‖ ≤
      |w (σ i)-w i| * ‖v (σ i)‖)
    {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (lt : r < 1) (near : r⁻¹ - 1 = b/2)
    {v : ι → X} (one : ‖v‖ = 1) (small : ‖T v‖ < (1-r)*(b/4)) :
    ∃ u, ∑ i, ‖T u i‖ < b * ∑ i, ‖u i‖ := by
  classical
  obtain ⟨j,_,maxj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) Finset.univ_nonempty
  have unit : 1 ≤ ‖v j‖ := one.ge.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun i => maxj i (Finset.mem_univ _)))
  obtain ⟨w,center,total,ed⟩ := weights σ j hr lt
  let u := fun i => w i • v i
  have eq (i) : ‖u i‖ = w i*‖v i‖ := by
    simp [u,norm_smul,abs_of_nonneg (ed i).1]
  have big : 1 ≤ ∑ i, ‖u i‖ := by
    apply le_trans _ (Finset.single_le_sum (f := fun i => ‖u i‖) (fun i _ => norm_nonneg _)
      (Finset.mem_univ j))
    rw [eq]; exact one_le_mul_of_one_le_of_one_le center unit
  have pos : 0 < ∑ i, w i :=
    (zero_lt_one.trans_le center).trans_le (Finset.single_le_sum (f := w)
      (fun i _ => (ed i).1) (Finset.mem_univ j))
  have row (i) : ‖T u i‖ ≤ b/2*‖u (σ i)‖ + w i*‖T v‖ := by
    apply (norm_le_norm_sub_add (T u i) (w i • T v i)).trans
    apply add_le_add
    · rw [eq,← mul_assoc,← near]
      exact (band w v i).trans (mul_le_mul_of_nonneg_right (ed i).2 (norm_nonneg _))
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ed i).1]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (ed i).1
  refine ⟨u,(Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)).trans_lt ?_⟩
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,Equiv.sum_comp σ (fun i => ‖u i‖)]
  nlinarith [mul_lt_mul_of_pos_left small pos,mul_le_mul_of_nonneg_right total hb.le]
#print axioms sum_small

end GlobalEnvZ.Variation
