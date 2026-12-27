import NetWeakCaptureGlobal
import LeanTheory.Design.EnvZScarceSensor
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace WeakCapture
open Coupled Coupled.Wide Profile Cube Partition
open Critical Critical.Cut
variable {b g d f l : ℝ}

theorem unchanged (v : ℝ) : radius (Function.update k 5 v) R = radius k R := by
  simp [radius,Cut.limit,slopeBound,fraction,load,gain,Function.update]

theorem uniform (hk : ∀ i, 0 < k i) (hr : 0 < R) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ v E m : ℝ, 0 < v → 0 < E → 0 ≤ m →
      (m = 0 → Growth.Y (Function.update k 5 v) < R) →
      v*E < ρ → m*E < R*ρ → ClassGlobal (Function.update k 5 v) m E R := by
  refine ⟨radius k R,radius_pos hk hr,?_⟩
  intro v E m pv he hm hy ve me
  have hv : ∀ i, 0 < Function.update k 5 v i := by
    intro i
    by_cases hi : i = 5
    · simpa [hi]
    simpa [hi] using hk i
  apply scale hv he hr hm hy
  rw [unchanged,Function.update_self,max_mul_of_nonneg _ _ he.le]
  apply max_lt _ ve
  rw [div_mul_eq_mul_div,div_lt_iff₀ hr]
  rwa [mul_comm (radius k R)]

#print axioms unchanged
#print axioms uniform
end WeakCapture
end
end GlobalEnvZ.Crossing.Net
