import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

open Set Metric
open scoped NNReal
namespace GlobalEnvZ.Variation

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- A small residual without a nearby zero forces small minimum gain. -/
theorem small_gain {F : X → X} {T : X →L[ℝ] X} {b r : ℝ}
    (hb : 0 < b) (hr : 0 < r)
    (approx : ApproximatesLinearOn F T (closedBall 0 r) ⟨b/2,by positivity⟩)
    (small : ‖F 0‖ ≤ b/2*r) (no : ∀ w ∈ closedBall (0:X) r, F w ≠ 0) :
    ∃ v, ‖v‖ = 1 ∧ ‖T v‖ < b := by
  by_contra! h
  have lower (x : X) : b * ‖x‖ ≤ ‖T x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    have p := norm_pos_iff.mpr hx
    have u := h (‖x‖⁻¹ • x) (by simp [norm_smul,p.ne'])
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),
      le_inv_mul_iff₀ p,mul_comm] at u
    exact u
  have onto : Function.Surjective T := by
    apply (LinearMap.injective_iff_surjective (f := T.toLinearMap)).mp
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    change T x = 0 at hx
    by_contra ne
    have := (mul_pos hb (norm_pos_iff.mpr ne)).trans_le (lower x)
    simp [hx] at this
  choose g hg using onto
  let right : T.NonlinearRightInverse :=
    ⟨g,⟨b⁻¹,by positivity⟩,fun y => (le_inv_mul_iff₀ hb).mpr (by simpa [hg] using lower (g y)),hg⟩
  let := FiniteDimensional.completeSpace ℝ X
  have surj := approx.surjOn_closedBall_of_nonlinearRightInverse right hr.le Subset.rfl
  have mem : (0:X) ∈ closedBall (F 0) (((right.nnNorm:ℝ)⁻¹ - b/2)*r) := by
    rw [mem_closedBall,dist_zero_left]
    change ‖F 0‖ ≤ ((b⁻¹)⁻¹ - b/2)*r
    rwa [inv_inv,show b-b/2=b/2 by linarith]
  obtain ⟨x,hx,z⟩ := surj mem
  exact no x hx z

#print axioms small_gain
end GlobalEnvZ.Variation
