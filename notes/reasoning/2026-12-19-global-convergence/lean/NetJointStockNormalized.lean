import NetJointStockAxes
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace JointStock

open Critical Critical.Cut WeakCapture
variable {b g d f l : ℝ}

theorem normalized (hk : ∀ i, 0 < k i) (unit : k 8 = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v E R m : ℝ, 0 < v → 0 < E → 0 < R → 0 ≤ m →
      (m = 0 → Growth.Y (Function.update k 5 v) < R) → v*E*R < δ →
      ClassGlobal (Function.update k 5 v) m E R := by
  obtain ⟨r,pr,h⟩ := axes hk
  have t := positive hk
  refine ⟨min (rate k) (rate k*r/2),lt_min t (by positivity),?_⟩
  intro v E R m pv pe pR hm hy small
  rcases lt_or_ge (min E R) r with sm|big
  · exact h v E R m pv pe pR hm hy sm
  obtain ⟨a,b⟩ := le_min_iff.mp big
  obtain ⟨u,w⟩ := lt_min_iff.mp small
  have hv : ∀ i, 0 < Function.update k 5 v i := by
    intro i
    by_cases hi : i = 5
    · simpa [hi]
    simpa [hi] using hk i
  apply scale hv pe pR hm hy
  · rw [rate_eq,Function.update_self]
    apply lt_of_mul_lt_mul_right _ pr.le
    linarith only [w,mul_le_mul_of_nonneg_left a (mul_pos pv pR).le,
      mul_le_mul_of_nonneg_left b (mul_pos pv pe).le]
  · simpa [rate_eq,Function.update,unit] using u

#print axioms normalized
end JointStock
end
end GlobalEnvZ.Crossing.Net
