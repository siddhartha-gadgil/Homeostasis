import VariationAreaMeasure
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory
namespace Transverse

def quadratic (F : Pair → ℝ) := ∀ (x w : Species) (r : ℝ), F (x,r • w) = r^2 * F (x,w)

theorem scale_deriv (hm : 0 < m) (h : invariant k m E R S)
    {u : Pair} (hu : u.1 ∈ S)
    {F : Pair → ℝ} (hf : AreaTest k m E R F) (df : ContDiff ℝ 1 F)
    (quad : quadratic F) (r c : ℝ) :
    let v : Pair := (u.1,r • (u.2 - c • velocity k m E R u.1))
    fderiv ℝ F v (areaField k m E R v) = r^2 * fderiv ℝ F u (areaField k m E R u) := by
  obtain ⟨q⟩ := model k E R (region_compact m E R)
  have d (w : Species) : HasDerivAt (fun t => F (q.tangentFlow t (u.1,w)))
      (fderiv ℝ F (u.1,w) (areaField k m E R (u.1,w))) 0 := by
    have p := (q.physical hm h hu 0).2.prodMk (q.push_deriv hm h hu 0 w)
    rw [q.push_zero,ContinuousLinearMap.id_apply,show q.move 0 u.1 = u.1 by simp [Model.move]] at p
    change HasDerivAt (fun t => q.tangentFlow t (u.1,w)) (areaField k m E R (u.1,w)) 0 at p
    exact (df.differentiable (by norm_num) (u.1,w)).hasFDerivAt.comp_hasDerivAt_of_eq 0 p
      (by simp [Model.tangentFlow,Model.move])
  let w := r • (u.2 - c • velocity k m E R u.1)
  have eq : (fun t => F (q.tangentFlow t (u.1,w))) =
      fun t => r^2 * F (q.tangentFlow t (u.1,u.2)) := by
    funext t
    simp only [Model.tangentFlow,w,map_smul,map_sub,q.push_velocity hm h hu]
    rw [quad _ _ _,hf.2.2]
  have b := d w
  rw [eq] at b
  exact b.unique ((d u.2).const_mul _)

theorem gradient_mem (hm : 0 < m) (h : invariant k m E R S)
    (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    {F : Pair → ℝ} (hf : AreaTest k m E R F) (df : ContDiff ℝ 1 F) (quad : quadratic F)
    (g : C(sectionSet k m E R S,ℝ))
    (eq : ∀ u, g u = fderiv ℝ F u.val (areaField k m E R u.val)) :
    g ∈ gradients h no := by
  refine ⟨F,hf,fun u hu tr => ⟨df.differentiable (by norm_num) u,?_⟩⟩
  let f := velocity k m E R u.1
  have ne := norm_ne_zero_iff.mpr (nz tr)
  rw [eq]
  have e := scale_deriv hm h hu hf df quad ‖strip f u.2‖⁻¹ (coeff f u.2)
  dsimp only at e
  unfold unit strip
  unfold strip at e ne
  unfold f at e
  rw [e]
  field_simp

#print axioms gradient_mem
end Transverse
end
end GlobalEnvZ.Variation
