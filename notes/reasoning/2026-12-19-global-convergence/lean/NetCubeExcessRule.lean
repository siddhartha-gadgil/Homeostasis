import NetCubeExcessMix
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Cube
open Coupled Coupled.Wide Profile

namespace Excess
set_option maxHeartbeats 1500000 in
theorem rule (p : Species) (l d i n m o r y : ℝ) (v g : Vec) (a : ℝ) :
    let u := Cube.motion p l d m o r y v + (a*(flux p m o+m)) • inc d p v
    let z := charge (tailWeights l) d i n v
    pairing g u + a*pairing z u = pairing g (Cube.motion p l d m o r y v) +
      a*pairing ![v 0,g 1,g 2,z 3,z 4,z 5] (motion p l d m o r y v) := by
  simp [pairing,charge,tailWeights,motion,Cube.motion,inc,flux]
  ring

theorem combine {a b c d e f : ℝ} (ha : 0 ≤ a)
    (eq : b+a*c = d+a*e) (q : 0 ≤ -d-f) (w : 0 ≤ -e-f) :
    0 ≤ -(1/(1+a)*b+(1-1/(1+a))*c)-f := by
  have pos : 0 < 1+a := by positivity
  field_simp
  linarith only [eq,q,mul_nonneg ha w]
#print axioms rule
end Excess
end Cube
end
end GlobalEnvZ.Crossing.Net
