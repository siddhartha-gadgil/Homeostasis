import NetCubeGlobal
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Cube
open Coupled Coupled.Wide Profile

namespace Excess

def tailWeights (l : ℝ) : Coeff :=
  ⟨0,0,0,lerp l 0.222 0.2515,lerp l 0.403 0.42,0,0,
    lerp l 0.003234 0.000582,lerp l (-0.000908) (-0.000289),
    lerp l 0.003474 0.001396,0,0,0,0,0⟩

def fees (p : Species) (l d i n : ℝ) (v : Vec) : Vec :=
  let a := Cube.fees p l d i n v
  let b := charge (tailWeights l) d i n v
  ![v 0,a 1,a 2,b 3,b 4,b 5]

def motion (p : Species) (l d m o r y : ℝ) (v : Vec) : Vec :=
  let J := (o*p 7+m*(p 6+p 7))/p 5
  let F := (o*p 7+m*(p 6+p 7+p 3+p 5))/p 2
  ![o*(((p 0+(1-l)*p 7)/p 1)*(v 1-v 0)+l*v 4-v 0),
    (F+m)*((p 2/p 1)*(v 0-v 1)+d*(v 2-v 1)),
    (F+m)*(v 1-v 2),
    (J+m)*p 5/(p 3*p 4)*(-r*(v 2+v 3)-p 3*(v 5+v 3))-(J+m)*v 3,
    (o+m)*p 7/(p 0*p 6)*(y*(v 0-v 4)+p 0*(v 5-v 4))-(o+m)*v 4,
    J*v 3-o*v 4-m*v 5]

def loss (p : Species) (l d i n m o r y : ℝ) (v : Vec) :=
  -pairing (fees p l d i n v) (motion p l d m o r y v) -
    m/100000000*(v 5)^2

def margin (l d i n m o r y : ℝ) :=
  ∀ v : Vec, ((v 0)^2+(v 1)^2+(v 2)^2+(v 3)^2+(v 4)^2+(v 5)^2)/10^11 ≤
    loss sample l d i n m o r y v

end Excess
end Cube
end
end GlobalEnvZ.Crossing.Net
