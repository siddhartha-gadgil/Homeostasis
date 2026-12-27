import NetRatioCubeLoadScale
import NetRatioCubeLimitInside
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace RatioCube.Load
open Coupled Coupled.Wide Profile Cube

def last (l i n t : ℝ) (v : Vec) : Vec :=
  let w := Limit.tail l
  ![v 0,0,0,w.e*v 3+w.i*v 5,w.f*v 4+w.j*v 5,
    t*((1-i)*w.i*v 3+(1-n)*w.j*v 4)+w.w*v 5]

set_option maxHeartbeats 1500000 in
theorem rule (l d i n t m M o r y a : ℝ) (v g : Vec) :
    let u := move l d m M o r y a v
    let z := last l i n t v
    pairing g u + a*pairing z u = pairing g (motion l d m M o r y v) +
      a*pairing ![z 0,g 1,g 2,z 3,z 4,z 5] (Limit.motion l d m M o r y v) := by
  simp [move,pairing,last,Limit.motion,motion,Excess.inc,base]
  ring

theorem splice (l d i n t : ℝ) (v : Vec) :
    let g := priceAt l d i n t v
    let z := last l i n t v
    ![z 0,g 1,g 2,z 3,z 4,z 5] = Limit.priceAt l d i n t v := by
  ext j
  fin_cases j <;> simp [priceAt,last,Limit.priceAt,Limit.tail,charge]
  ring

#print axioms rule
end RatioCube.Load
end
end GlobalEnvZ.Crossing.Net
