import NetSlowCoreBoundaryAreaGauge
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
variable {W : Pair → ℝ}

theorem area_formula (a : AreaTest k m E R W) (b : quadratic W) (d : ContDiff ℝ 1 W)
    (u : Pair) :
    fderiv ℝ W u (cleared k m E R u) = speed k m E R u *
      (fderiv ℝ W u (areaField k m E R u) - 2 * instant k m E R u * W u) := by
  let F := velocity k m E R u.1
  let L := tilt F (fderiv ℝ (velocity k m E R) u.1) u.2
  let D := speed k m E R u
  let r := instant k m E R u
  have e : cleared k m E R u = D • areaField k m E R u - (0,(D*r) • u.2 - (-L) • F) := by
    apply Prod.ext
    · simp [cleared,areaField,D,speed]
    simp only [cleared,areaField,Prod.snd_sub,Prod.smul_snd,D,r,L,F,speed,instant,
      neg_smul,smul_sub,← mul_smul]
    abel
  rw [e,map_sub,map_smul,smul_eq_mul,gauge_rate a b d]
  unfold D r
  ring

theorem log_defect (a : AreaTest k m E R W) (b : quadratic W) (d : ContDiff ℝ 1 W)
    (u : Pair) {L : ℝ → ℝ} (l : HasDerivAt L (W u)⁻¹ (W u)) (pw : 0 < W u) :
    defect k m E R (fun v => L (W v) / 2) u =
      speed k m E R u / (2 * W u) * fderiv ℝ W u (areaField k m E R u) := by
  have j := (l.div_const 2).hasFDerivAt.comp u (d.differentiable one_ne_zero u).hasFDerivAt
  unfold defect
  rw [show fderiv ℝ (fun v => L (W v) / 2) u = _ from j.fderiv]
  change _ + (fderiv ℝ W u (cleared k m E R u) * ((W u)⁻¹ / 2)) = _
  rw [area_formula a b d]
  field_simp
  ring

end Rim
#print axioms Rim.log_defect
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
