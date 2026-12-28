import NetSlowCoreBoundaryDual
import TauCeti.Analysis.Calculus.ParametricIntegral.CompactSupport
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
theorem base_test (law : MomentLaw k m E R S μ) (P : Species → ℝ) (cp : ContDiff ℝ 1 P)
    (t : ℝ) :
    (∫ u, speed k m E R u.val *
      fderiv ℝ P (q.move t u.val.1) (velocity k m E R (q.move t u.val.1)) ∂μ) = 0 := by
  let G := fun u : Pair => P (q.move t u.1)
  have cg : ContDiff ℝ 1 G := cp.comp
    ((q.move_regular.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp
      (f := fun u : Pair => (t,u.1)) (by fun_prop))
  rw [← law.2.2 G cg]
  apply integral_congr_ae
  filter_upwards with u
  have a := (cp.differentiable one_ne_zero (q.move t u.val.1)).hasFDerivAt
  have b : HasFDerivAt (q.move t) (q.push t u.val.1) u.val.1 := (q.move_diff t _).hasFDerivAt
  have d := a.comp u.val (b.comp u.val (hasFDerivAt_fst (𝕜 := ℝ) (p := u.val)))
  have e := d.fderiv
  rw [show fderiv ℝ G u.val = _ from e,clear_eq (h.nonzero _ u.property.1),
    map_smul,smul_eq_mul,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  rw [← push_field q hm h u.property.1]
  rfl

end Rim
#print axioms Rim.base_test
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
