import NetSlowCoreBoundarySpeedSlope
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory

theorem adjust (H : Edge k m E R p S) (P : Pair → ℝ) (cp : ContDiff ℝ 1 P) (c : ℝ) :
    ∃ Q : Pair → ℝ, ContDiff ℝ 1 Q ∧ ∀ u ∈ liftSet k m E R S,
      defect k m E R Q u = defect k m E R P u + c * longitudinal k m E R u.1 := by
  have ps (u) (hu : u ∈ liftSet k m E R S) : 0 < speed k m E R u :=
    size_pos (H.nonzero _ hu.1)
  have d : ContDiff ℝ 1 (speed k m E R) := speed_smooth
  obtain ⟨L,cl,l⟩ := safe_log (lift_compact H.minimal.1.1.compact) _ d.continuous ps
  refine ⟨fun v => P v + c * (L (speed k m E R v) / 2),
    cp.add (contDiff_const.mul ((cl.comp d).div_const 2)),?_⟩
  intro u hu
  have j := ((l u hu).div_const 2).hasFDerivAt.comp u (d.differentiable one_ne_zero u).hasFDerivAt
  have y := (cp.differentiable one_ne_zero u).hasFDerivAt.add (j.const_smul c)
  unfold defect
  rw [show fderiv ℝ (fun v => P v + c * (L (speed k m E R v) / 2)) u = _ from y.fderiv]
  change speed k m E R u * instant k m E R u + (fderiv ℝ P u (cleared k m E R u) +
    c * (fderiv ℝ (speed k m E R) u (cleared k m E R u) * ((speed k m E R u)⁻¹ / 2))) = _
  rw [speed_slope]
  have nz := (ps u hu).ne'
  field_simp
  ring

end Rim
#print axioms Rim.adjust
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
