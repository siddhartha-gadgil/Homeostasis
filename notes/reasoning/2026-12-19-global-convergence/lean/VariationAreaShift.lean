import VariationAreaWindow
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory
namespace Transverse
variable (q : Model k E R (region m E R))

theorem shift_mem (hm : 0 < m) (h : invariant k m E R S)
    (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    {F : Pair → ℝ} (hf : AreaTest k m E R F) (quad : quadratic F) (t : ℝ)
    (g : C(sectionSet k m E R S,ℝ))
    (eq : ∀ u, g u = F (q.tangentFlow t u.val) - F u.val) : g ∈ temporal q h no := by
  refine ⟨window q F t,window_cont q hf.1 t,?_,?_,?_⟩
  · intro x
    simp [window,Model.tangentFlow,hf.2.1]
  · intro x hx v c
    have a (s : ℝ) : F (q.tangentFlow s (x,v-c • velocity k m E R x)) =
        F (q.tangentFlow s (x,v)) := by
      simp only [Model.tangentFlow,map_sub,map_smul,q.push_velocity hm h hx,hf.2.2]
    simp only [window,a]
  intro u hu tr
  let f := velocity k m E R u.1
  have b (s : ℝ) :
      F (q.tangentFlow s (u.1,unit f u.2)) =
      ‖strip f u.2‖⁻¹ ^ 2 * F (q.tangentFlow s u) := by
    unfold unit
    simp only [Model.tangentFlow,map_smul]
    rw [quad _ _ _]
    unfold strip f
    rw [map_sub,map_smul,q.push_velocity hm h hu,hf.2.2]
  have z := b 0
  rw [origin,origin] at z
  have p := norm_ne_zero_iff.mpr (nz tr)
  unfold f at b z
  rw [eq,b,z,← mul_sub,← mul_assoc,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ p),one_mul]
  exact window_deriv q hf.1 t u

theorem shift (hm : 0 < m) (h : invariant k m E R S)
    (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    {μ : Measure (sectionSet k m E R S)} [IsProbabilityMeasure μ]
    (ann : ∀ g ∈ temporal q h no, ∫ u, g u ∂μ = 0)
    {F : Pair → ℝ} (hf : AreaTest k m E R F) (quad : quadratic F) (t : ℝ) :
    ∫ u, F (q.tangentFlow t u.val) ∂μ = ∫ u, F u.val ∂μ := by
  let := isCompact_iff_compactSpace.mp (compact (k := k) (m := m) (E := E) (R := R) h.1.compact)
  let a : C(sectionSet k m E R S,ℝ) :=
    ⟨fun u => F (q.tangentFlow t u.val),hf.1.comp ((q.tangentFlow_cont t).comp continuous_subtypeVal)⟩
  let b : C(sectionSet k m E R S,ℝ) := ⟨fun u => F u.val,hf.1.comp continuous_subtypeVal⟩
  have e := ann (a-b) (shift_mem q hm h no hf quad t _ (fun _ => rfl))
  change ∫ u, a u - b u ∂μ = 0 at e
  rw [integral_sub (a.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (b.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at e
  exact sub_eq_zero.mp e

#print axioms shift
end Transverse
end
end GlobalEnvZ.Variation
