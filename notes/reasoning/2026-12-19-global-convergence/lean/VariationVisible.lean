import VariationRigidity
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory
namespace Projection
variable (d : Projection)

variable {d : Projection} {μ : Measure (d.normals k m E R S)}

def moments (μ : Measure (d.normals k m E R S)) :=
  ∀ w : Species → ℝ, ContDiff ℝ 1 w → ∀ v : Species, envzCons v = 0 →
    ∫ u, rate k m E R w v u.val ∂μ = 0

def unseen (μ : Measure (d.normals k m E R S)) (v : Species) :=
  ∀ u ∈ μ.support, u.val.2 v = 0

theorem propagate [IsProbabilityMeasure μ] (hs : IsCompact S) (a : moments μ)
    {v w : Species} (hv : envzCons v = 0) (hw : envzCons w = 0) (hide : unseen μ v)
    (e : ∀ u ∈ μ.support,
      u.val.2 (fderiv ℝ (velocity k m E R) u.val.1 v) = u.val.2 w) : unseen μ w := by
  let := isCompact_iff_compactSpace.mp (d.compact (k := k) (m := m) (E := E) (R := R) hs)
  let f := fun (y : Species) (u : d.normals k m E R S) => rate k m E R (fun _ => 1) y u.val
  have integ (y) : Integrable (f y) μ :=
    ((rate_cont k m E R contDiff_const y).comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let g := fun u : d.normals k m E R S => 2 * (u.val.2 w)^2
  have c : Continuous g := by unfold g; fun_prop
  have eq : g =ᵐ[μ] f w - f (v+w) := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with u hu
    simp [g,f,rate,map_add,hide u hu,e u hu]
    ring
  have z : ∫ u, g u ∂μ = 0 := by
    rw [integral_congr_ae eq]
    simp only [Pi.sub_apply,integral_sub (integ w) (integ (v+w))]
    exact sub_eq_zero.mpr ((a (fun _ => 1) contDiff_const w hw).trans
      (a (fun _ => 1) contDiff_const (v+w) (by rw [map_add,hv,hw,add_zero])).symm)
  have ae := (integral_eq_zero_iff_of_nonneg (f := g) (fun u => by unfold g; positivity)
    (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp z
  intro u hu
  have r : g u = 0 := Measure.support_subset_of_isClosed (isClosed_eq c continuous_const) ae hu
  simpa [g] using r

#print axioms propagate

end Projection
end
end GlobalEnvZ.Variation
