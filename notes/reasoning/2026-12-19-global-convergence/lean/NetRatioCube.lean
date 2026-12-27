import NetCubeExcessRatio
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace RatioCube
open Coupled Coupled.Wide Profile Cube

def seed (l d i : ℝ) : Coeff :=
  ⟨lerp l (lerp i (1634843) (1800050)) (lerp i (682528) (780884))/1000000,
    lerp l (lerp i (-400817) (-366849)) (lerp i (-147510) (-159093))/1000000,
    lerp l (lerp d (lerp i (600587) (510383)) (lerp i (546034) (455587))) (lerp d (lerp i (110836) (100818)) (lerp i (351862) (368989)))/1000000,
    lerp l (lerp d (1279878) (1551369)) (lerp d (697239) (722912))/1000000,
    lerp l (lerp d (lerp i (512621) (519827)) (lerp i (504708) (505432))) (lerp d (lerp i (323895) (331721)) (lerp i (369174) (372386)))/1000000,
    0,0,0,0,0,
    lerp l (lerp i (-209495) (-279468)) (lerp i (4170) (-1318))/1000000,
    lerp l (207841) (257283)/1000000,
    lerp l (lerp d (-77440) (-147264)) (lerp d (-48650) (144355))/1000000,
    lerp l (lerp d (lerp i (83407) (82648)) (lerp i (-13249) (-8563))) (lerp d (lerp i (-11026) (-8681)) (lerp i (-27279) (-26647)))/1000000,
    lerp l (lerp d (-69404) (12160)) (lerp d (18403) (18996))/1000000⟩

def axis : Vec := ![2,4,9,3,1,-600]
def dual (l : ℝ) : Vec := ![2,4-2*l,0,3/2,1/2,2*l-5/2]
def weightsAt (l d i n : ℝ) := retune (seed l d i) axis (dual l) d i n

def motion (l d m M o r y : ℝ) (v : Vec) : Vec :=
  let J := (o+200*M)/3
  let F := (o+200*M+13*m)/5
  ![o*((1-l/2)*(v 1-v 0)+l*v 4-v 0),
    (F+m)*(5/2*(v 0-v 1)+d*(v 2-v 1))+(1-d)*(J*v 3-m*v 1),
    F*(v 1-v 2)+J*v 3-m*v 2,
    (J+m)/2000*(-r*(v 2+v 3)-10*(v 5+200*v 3)),
    (o+m)/200*(y*(v 0-v 4)+v 5-200*v 4),
    J*v 3-o*v 4-M*v 5]

def priceAt (l d i n a : ℝ) (v : Vec) : Vec :=
  let q := charge (weightsAt l d i n) d i n v
  ![v 0,q 1,q 2,q 3,q 4,(1-a)*((5/2-2*l)/600*v 5)+a*q 5]

def loss (l d i n a m M o r y : ℝ) (v : Vec) :=
  -pairing (priceAt l d i n a v) (motion l d m M o r y v) -
    M/100000000*(v 5)^2

def margin (l d i n a m M o r y b : ℝ) :=
  ∀ v : Vec, ((v 0)^2+(v 1)^2+(v 2)^2+(v 3)^2+(v 4)^2+(v 5)^2)/10^11 ≤
    loss l d i n a m M o r y v + b*(v 5)^2

end RatioCube
end
end GlobalEnvZ.Crossing.Net
