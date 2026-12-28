import NetSlowCoreBoundaryBaseTest
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
variable (q : Model k E R (region m E R))
variable (hm : 0 ≤ m) (h : Edge k m E R p S)
variable {μ : Measure (liftSet k m E R S)}

include hm h in
theorem base_mean (law : MomentLaw k m E R S μ) (P : Species → ℝ) (cp : ContDiff ℝ 1 P)
    (r : ℝ) :
    (∫ u, speed k m E R u.val * P (q.move r u.val.1) ∂μ) =
      ∫ u, speed k m E R u.val * P u.val.1 ∂μ := by
  let X := liftSet k m E R S
  let : CompactSpace X := isCompact_iff_compactSpace.mp (lift_compact h.minimal.1.1.compact)
  have : IsProbabilityMeasure μ := law.1
  let A := fun t (u : X) => speed k m E R u.val * P (q.move t u.val.1)
  let B := fun t (u : X) => speed k m E R u.val *
    fderiv ℝ P (q.move t u.val.1) (velocity k m E R (q.move t u.val.1))
  have z (t : ℝ) : HasDerivAt (fun s => ∫ u, A s u ∂μ) 0 t := by
    have c : Continuous (fun v : ℝ × X => q.move v.1 v.2.val.1) :=
      q.move_regular.continuous.comp (f := fun v : ℝ × X => (v.1,v.2.val.1)) (by fun_prop)
    have cs : Continuous (fun u : X => speed k m E R u.val) :=
      continuous_speed.comp continuous_subtypeVal
    have ca : Continuous (Function.uncurry A) :=
      (cs.comp continuous_snd).mul (cp.continuous.comp c)
    have cb : Continuous (Function.uncurry B) := (cs.comp continuous_snd).mul
      (((cp.continuous_fderiv one_ne_zero).comp c).clm_apply ((smooth_velocity k m E R).continuous.comp c))
    have eq : (∫ u, B t u ∂μ) = 0 := base_test q hm h law P cp t
    rw [← eq]
    apply hasDerivAt_integral_of_compact_support (D := A) (D₁ := B)
      univ_mem isCompact_univ _ cb.continuousOn
    · intro s _ u
      exact (((cp.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s
        (physical q hm h.minimal.1 u.property.1 s).2)).const_mul _
    · simp
    · intro s _
      exact ca.comp (f := fun u => (s,u)) (continuous_const.prodMk continuous_id)
  have j := is_const_of_deriv_eq_zero (fun s => (z s).differentiableAt)
    (fun s => (z s).deriv) r 0
  simpa [A,Model.move] using j

end Rim
#print axioms Rim.base_mean
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
