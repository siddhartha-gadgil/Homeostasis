import NetRatioCubeTotals
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace RatioCube.Limit
open Coupled Coupled.Wide Profile Cube

def tail (l : ℝ) : Coeff :=
  ⟨0,0,0,lerp l 0.187272 0.242632,lerp l 0.372984 0.417718,0,0,
    lerp l 0.002983 0.000535,lerp l (-0.000914) (-0.000263),
    lerp l 0.003339 0.001370,0,0,0,0,0⟩

def motion (l d m M o r y : ℝ) (v : Vec) : Vec :=
  let J := (o+200*M)/3
  let F := (o+200*M+13*m)/5
  ![o*((1-l/2)*(v 1-v 0)+l*v 4-v 0),
    (F+m)*(5/2*(v 0-v 1)+d*(v 2-v 1)),
    (F+m)*(v 1-v 2),
    (J+m)/2000*(-r*(v 2+v 3)-10*(v 5+200*v 3)),
    (o+m)/200*(y*(v 0-v 4)+v 5-200*v 4),
    J*v 3-o*v 4-M*v 5]

def priceAt (l d i n a : ℝ) (v : Vec) : Vec :=
  let q := charge (weightsAt l d i n) d i n v
  let w := charge (tail l) d i n v
  ![v 0,q 1,q 2,w 3,w 4,(1-a)*((tail l).w*v 5)+a*w 5]

def loss (l d i n a m M o r y : ℝ) (v : Vec) :=
  -pairing (priceAt l d i n a v) (motion l d m M o r y v) -
    M/100000000*(v 5)^2

def margin (l d i n a m M o r y b : ℝ) :=
  ∀ v : Vec, ((v 0)^2+(v 1)^2+(v 2)^2+(v 3)^2+(v 4)^2+(v 5)^2)/10^11 ≤
    loss l d i n a m M o r y v + b*(v 5)^2

end RatioCube.Limit
end
end GlobalEnvZ.Crossing.Net
