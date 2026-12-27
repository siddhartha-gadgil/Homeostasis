import NetCoupledCone
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Cube
open Coupled Coupled.Wide Profile

def lerp (x a b : ℝ) := (1-x)*a+x*b

def seed (l d i : ℝ) : Coeff :=
  ⟨lerp l (lerp i (163552) (178440)) (lerp i (66603) (77697))/100000,
    lerp l (lerp i (-38728) (-39111)) (lerp i (-14370) (-15595))/100000,
    lerp l (lerp d (lerp i (56886) (51480)) (lerp i (56069) (50871))) (lerp d (lerp i (10895) (9535)) (lerp i (37866) (38919)))/100000,
    lerp l (lerp d (125565) (151571)) (lerp d (65353) (75921))/100000,
    lerp l (lerp d (lerp i (50755) (51407)) (lerp i (50155) (50283))) (lerp d (lerp i (31597) (33436)) (lerp i (35589) (35659)))/100000,
    0,0,0,0,0,
    lerp l (lerp i (-20826) (-27064)) (lerp i (577) (-835))/100000,
    lerp l (20763) (25908)/100000,
    lerp l (lerp d (-6647) (-14096)) (lerp d (-3963) (14378))/100000,
    lerp l (lerp d (lerp i (8243) (8364)) (lerp i (-1334) (-964))) (lerp d (lerp i (-1037) (-580)) (lerp i (-2244) (-2153)))/100000,
    lerp l (lerp d (-6755) (1095)) (lerp d (2152) (1436))/100000⟩

def retune (q : Coeff) (v u : Vec) (d i n : ℝ) : Coeff :=
  let g := (u 1-(q.a*v 1+q.u*(1-i)*v 3+q.t*(1-n)*v 4+q.b*v 2))/v 5
  let h := (u 2+d*u 1-(q.b*(1-d)*v 1+q.d*v 2+q.v*(1-i)*v 3+q.n*(1-n)*v 4))/v 5
  let jC := (u 3-(q.e*v 3+q.u*(1-d)*v 1+q.v*v 2+q.s*(1-n)*v 4))/v 5
  let j := (u 4-(q.f*v 4+q.t*(1-d)*v 1+q.n*v 2+q.s*(1-i)*v 3))/v 5
  let w := (u 5-(g*(1-d)*v 1+h*v 2+jC*(1-i)*v 3+j*(1-n)*v 4))/v 5
  {q with g,h,i := jC,j,w}

def weightsAt (p : Species) (l d i n : ℝ) :=
  retune (seed l d i) (nullDir p) (left p l) d i n

def charge (q : Coeff) (d i n : ℝ) (v : Vec) : Vec :=
  ![v 0,q.a*v 1+q.u*(1-i)*v 3+q.t*(1-n)*v 4+q.b*v 2+q.g*v 5,
    q.b*(1-d)*v 1+q.d*v 2+q.v*(1-i)*v 3+q.n*(1-n)*v 4+q.h*v 5,
    q.e*v 3+q.u*(1-d)*v 1+q.v*v 2+q.s*(1-n)*v 4+q.i*v 5,
    q.f*v 4+q.t*(1-d)*v 1+q.n*v 2+q.s*(1-i)*v 3+q.j*v 5,
    q.g*(1-d)*v 1+q.h*v 2+q.i*(1-i)*v 3+q.j*(1-n)*v 4+q.w*v 5]

def motion (p : Species) (l d m o r y : ℝ) (v : Vec) : Vec :=
  let J := (o*p 7+m*(p 6+p 7))/p 5
  let F := (o*p 7+m*(p 6+p 7+p 3+p 5))/p 2
  ![o*(((p 0+(1-l)*p 7)/p 1)*(v 1-v 0)+l*v 4-v 0),
    (F+m)*((p 2/p 1)*(v 0-v 1)+d*(v 2-v 1))+(1-d)*(J*v 3-m*v 1),
    F*(v 1-v 2)+J*v 3-m*v 2,
    (J+m)*p 5/(p 3*p 4)*(-r*(v 2+v 3)-p 3*(v 5+v 3))-(J+m)*v 3,
    (o+m)*p 7/(p 0*p 6)*(y*(v 0-v 4)+p 0*(v 5-v 4))-(o+m)*v 4,
    J*v 3-o*v 4-m*v 5]

def loss (p : Species) (l d i n m o r y : ℝ) (v : Vec) :=
  -pairing (charge (weightsAt p l d i n) d i n v) (motion p l d m o r y v) -
    m/100000000*(v 5)^2

def margin (l d i n m o r y b : ℝ) :=
  ∀ v : Vec, ((v 0)^2+(v 1)^2+(v 2)^2+(v 3)^2+(v 4)^2+(v 5)^2)/10^11 ≤
    loss sample l d i n m o r y v + b*(v 5)^2

end Cube
end
end GlobalEnvZ.Crossing.Net
