import NetCoupledGlobal
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Coupled

namespace Wide
open Profile

abbrev Vec := Fin 6 → ℝ

def nullDir (p : Species) : Vec :=
  ![X p,Y p,U p,p 5,p 7,-(p 4+p 5)]

def flow (p : Species) (l m o D I N r y : ℝ) (v : Vec) : Vec :=
  let J := (o*p 7+m*(p 6+p 7))/p 5
  let F := (o*p 7+m*(p 6+p 7+p 3+p 5))/p 2
  ![((p 0+(1-l)*p 7)/p 1)*(v 1-v 0)+l*v 4-v 0,
    (F+D+m)*(p 2/p 1)*(v 0-v 1)+D*(v 2-v 1)+J*v 3-m*v 1,
    F*(v 1-v 2)+J*v 3-m*v 2,
    (J+I+m)*p 5/(p 3*p 4)*(-r*(v 2+v 3)-p 3*(v 5+v 3))-(J+I+m)*v 3,
    (o+N+m)*p 7/(p 0*p 6)*(y*(v 0-v 4)+p 0*(v 5-v 4))-(o+N+m)*v 4,
    J*v 3-o*v 4-m*v 5]

def edge (p : Species) (l : ℝ) := flow p l 0 1 0 0 0 0 (amount p)

def left (p : Species) (l : ℝ) : Vec :=
  let a := p 0
  let h := p 7
  let G := a+(1-l)*h
  let R := amount p
  ![X p,X p/h*G,0,X p/h*(a*p 4/R),X p/h*(a*p 6/R),
    X p/h*(a*(p 4+p 5)/R-G)]

def pairing (u v : Vec) :=
  u 0*v 0+u 1*v 1+u 2*v 2+u 3*v 3+u 4*v 4+u 5*v 5

set_option maxHeartbeats 1200000 in
theorem right_null (hp : ∀ i, 0 < p i) (l : ℝ) :
    edge p l (nullDir p) = 0 := by
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have h4 := hp 4
  have h5 := hp 5
  have h6 := hp 6
  ext i
  fin_cases i <;> norm_num [edge,flow,nullDir,amount,U,Y,X] <;> field_simp <;> ring

set_option maxHeartbeats 2500000 in
theorem left_null (hp : ∀ i, 0 < p i) (l : ℝ) (v : Vec) :
    pairing (left p l) (edge p l v) = 0 := by
  have h0 := hp 0
  have h1 := hp 1
  have h3 := hp 3
  have h4 := hp 4
  have h5 := hp 5
  have h6 := hp 6
  have h7 := hp 7
  have h2 := hp 2
  norm_num [pairing,left,edge,flow,amount]
  field_simp
  ring

#print axioms right_null
#print axioms left_null
end Wide
end Coupled
end
end GlobalEnvZ.Crossing.Net
