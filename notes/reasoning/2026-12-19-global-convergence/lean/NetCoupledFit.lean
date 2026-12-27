import NetCoupledEdge
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Coupled

namespace Wide
open Profile

def price (q : Coeff) (v : Vec) : Vec :=
  ![v 0,q.a*v 1+q.u*v 3+q.t*v 4+q.b*v 2+q.g*v 5,
    q.b*v 1+q.d*v 2+q.v*v 3+q.n*v 4+q.h*v 5,
    q.e*v 3+q.u*v 1+q.v*v 2+q.s*v 4+q.i*v 5,
    q.f*v 4+q.t*v 1+q.n*v 2+q.s*v 3+q.j*v 5,
    q.g*v 1+q.h*v 2+q.i*v 3+q.j*v 4+q.w*v 5]

def fit (q : Coeff) (n u : Vec) : Coeff :=
  let g := (u 1-(q.a*n 1+q.u*n 3+q.t*n 4+q.b*n 2))/n 5
  let h := (u 2-(q.b*n 1+q.d*n 2+q.v*n 3+q.n*n 4))/n 5
  let i := (u 3-(q.e*n 3+q.u*n 1+q.v*n 2+q.s*n 4))/n 5
  let j := (u 4-(q.f*n 4+q.t*n 1+q.n*n 2+q.s*n 3))/n 5
  let w := (u 5-(g*n 1+h*n 2+i*n 3+j*n 4))/n 5
  {q with g,h,i,j,w}

def tune (p : Species) (l : ℝ) := fit (blend l) (nullDir p) (left p l)

theorem fits {n u : Vec} (q : Coeff) (hn : n 5 ≠ 0) (h : n 0 = u 0) :
    price (fit q n u) n = u := by
  ext j
  fin_cases j <;> simp [price,fit,h,div_mul_cancel₀ _ hn]

theorem matched (hp : ∀ i, 0 < p i) (l : ℝ) :
    price (tune p l) (nullDir p) = left p l := by
  refine fits (n := nullDir p) (u := left p l) (blend l) ?_ rfl
  have h : 0 < p 4+p 5 := add_pos (hp 4) (hp 5)
  exact neg_ne_zero.mpr h.ne'

theorem symmetric (q : Coeff) (u v : Vec) :
    pairing (price q u) v = pairing (price q v) u := by
  simp [pairing,price]
  ring

set_option maxHeartbeats 1500000 in
theorem at_sample (l : ℝ) : tune sample l = blend l := by
  simp [tune,fit,blend,nullDir,left,amount,U,Y,X,sample,low,high,Coeff.mk.injEq]
  ring_nf
  simp

#print axioms matched
#print axioms at_sample
end Wide
end Coupled
end
end GlobalEnvZ.Crossing.Net
