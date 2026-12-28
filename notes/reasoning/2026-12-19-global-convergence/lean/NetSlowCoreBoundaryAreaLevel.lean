import NetSlowCoreBoundarySpeedFloor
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

theorem area_level (fail : Failure k m E R p z) (H : Edge k m E R p S)
    {μ : Measure (liftSet k m E R S)} (law : MomentLaw k m E R S μ)
    (a : AreaTest k m E R W) (b : quadratic W) (d : ContDiff ℝ 1 W)
    (pos : ∀ u ∈ liftSet k m E R S, 0 < W u)
    (neg : ∀ u ∈ liftSet k m E R S, fderiv ℝ W u (areaField k m E R u) ≤ 0)
    (i : Fin 8) (r : ℝ) :
    ∃ u ∈ liftSet k m E R S, fderiv ℝ W u (areaField k m E R u) = 0 ∧ u.1 i ≠ r := by
  obtain ⟨δ,pd,g⟩ := uniform_gap (D := {(k,m,E,R)}) isCompact_singleton
    (by simpa using fail.par)
  obtain ⟨L,cl,l⟩ := safe_log (lift_compact H.minimal.1.1.compact) W d.continuous pos
  let P := fun u => L (W u) / 2
  have cp : ContDiff ℝ 1 P := (cl.comp d).div_const 2
  have pp (u) (hu : u ∈ liftSet k m E R S) : 0 < speed k m E R u / (2 * W u) :=
    div_pos (size_pos (H.nonzero _ hu.1)) (mul_pos two_pos (pos u hu))
  have n (u) (hu : u ∈ liftSet k m E R S) : defect k m E R P u ≤ 0 := by
    rw [log_defect a b d u (l u hu) (pos u hu)]
    exact mul_nonpos_of_nonneg_of_nonpos (pp u hu).le (neg u hu)
  obtain ⟨u,hu,e,ne⟩ := equality_level H law pd (g (mem_singleton _) fail H law) P cp n i r
  rw [log_defect a b d u (l u hu) (pos u hu)] at e
  exact ⟨u,hu,(mul_eq_zero.mp e).resolve_left (pp u hu).ne',ne⟩

end Rim
#print axioms Rim.area_level
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
