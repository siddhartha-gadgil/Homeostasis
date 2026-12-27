import NetClosedProfileGlobal
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace LowSensor
open Coupled Coupled.Wide Profile Cube Partition

variable {a y z t c h : ℝ}

def state (s z t c h a y r : ℝ) : Species :=
  ![s,z*s,t*s,a/r*s,r,c*s,y,h*s]

def rates (z t c h a y A D I N O : ℝ) : Nine.Rates :=
  ![A,A/z,(D+O*h/t)*t/z,D,O*h/t,(I+O*h/c)*c/a,I,O*h/c,(N+O)*h/y,N,O]

set_option maxHeartbeats 2500000 in
theorem steady {A D I N O r : ℝ} (hs : 0 < s) (hz : 0 < z) (ht : 0 < t)
    (hc : 0 < c) (hh : 0 < h) (ha : 0 < a) (hy : 0 < y) (hr : 0 < r)
    (hA : 0 < A) (hD : 0 < D) (hI : 0 < I) (hN : 0 < N) (hO : 0 < O) :
    let v := rates z t c h a y A D I N O
    (∀ j, 0 < v j) ∧ Growth.PositiveSteady v 0 E R (state s z t c h a y r) := by
  intro v
  refine ⟨?_,?_,?_⟩
  · intro j
    fin_cases j <;> simp [v,rates] <;> positivity
  · intro j
    fin_cases j <;> simp [state] <;> positivity
  unfold Growth.Steady
  rw [envz_field]
  intro j
  fin_cases j <;> simp [v,rates,state] <;> field_simp <;> ring

#print axioms steady
end LowSensor
end
end GlobalEnvZ.Crossing.Net
