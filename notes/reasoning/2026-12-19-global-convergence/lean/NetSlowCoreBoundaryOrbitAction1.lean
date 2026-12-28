import NetSlowCoreBoundaryOrbitData
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
open Envelope
open Hex
namespace OrbitMetric

set_option maxHeartbeats 6000000 in
theorem action1 (i : Fin 9) (x : Minor) :
    ∃ l, transform i (transform 1 x) = transform l x := by
  refine ⟨(![1,1,2,4,4,5,7,7,8] : Fin 9 → Fin 9) i,?_⟩
  fin_cases i <;> simp [transform] <;>
    (ext j; fin_cases j <;> simp [map0,map1,map2,map3,map4,map5,map6,map7,map8] <;> ring)

end OrbitMetric
end Rim
#print axioms Rim.OrbitMetric.action1
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
