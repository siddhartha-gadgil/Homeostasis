import NetSlowCoreBoundaryTimeAverage
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Occupation
open MeasureTheory
variable {X : Type} [TopologicalSpace X] [CompactSpace X] (a : ℝ → X)

variable [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]

theorem preserve (ca : Continuous a) {μ : Measure X} [IsProbabilityMeasure μ]
    (h : stationary a μ) (r : ℝ) (T : C(X,X))
    (e : ∀ t ≥ 0, T (a t) = a (t+r)) : MeasurePreserving T μ μ := by
  refine ⟨T.continuous.measurable,?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map T.continuous.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  exact shift a ca h r g.toContinuousMap (g.toContinuousMap.comp T)
    fun t ht => congrArg g (e t ht)

end Occupation
#print axioms Occupation.preserve
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
