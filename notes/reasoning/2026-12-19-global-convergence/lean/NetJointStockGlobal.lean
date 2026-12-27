import NetJointStockUnits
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

open Critical.Filters

theorem global (hk : ∀ i, 0 < k i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b a E R m : ℝ, 0 < b → 0 < a → 0 < E → 0 < R → 0 ≤ m →
      (m = 0 → Growth.Y (Filters.bind k b a) < R) → (b*E)*(a*R) < δ →
      ClassGlobal (Filters.bind k b a) m E R := by
  have unit : Filters.bind k 1 1 8 = 1 := by simp [Filters.bind,Function.update]
  obtain ⟨δ,pd,h⟩ := normalized (bind_pos hk zero_lt_one zero_lt_one) unit
  refine ⟨δ,pd,?_⟩
  intro b a E R m pb pa pe pr pm hy small
  apply rescale hk pb pa pe pr pm hy
  have eq : Function.update (Filters.bind k 1 1) 5 (b/a) = Filters.bind k (b/a) 1 := by
    simp [Filters.bind]
  rw [← eq]
  apply h _ _ _ _ (div_pos pb pa) (mul_pos pa pe) (mul_pos pa pr) pm
  · intro hz
    rw [eq]
    have y : Growth.Y (Filters.bind k (b/a) 1) = a*Growth.Y (Filters.bind k b a) := by
      have h1 := hk 1
      have h3 := hk 3
      have h4 := hk 4
      have h10 := hk 10
      simp [Growth.Y,envzACRValue,Filters.bind,Function.update]
      field_simp
    rw [y]
    exact mul_lt_mul_of_pos_left (hy hz) pa
  · rwa [show b/a*(a*E)=b*E by field_simp]

#print axioms global
end JointStock
end
end GlobalEnvZ.Crossing.Net
