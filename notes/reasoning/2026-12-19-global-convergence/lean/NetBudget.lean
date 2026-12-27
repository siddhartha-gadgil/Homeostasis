import NetRegime
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Wide
open MeasureTheory Both
variable {n : ℝ}

structure Bal (k : Nine.Rates) (n E R : ℝ) (p : Species) : Prop where
  mass : p 0+p 1+p 2+p 3+p 5+p 7 = E
  reg : p 4+p 5+p 6+p 7 = R
  adp : 110*p 0+100*p 7 = 21*p 1
  atp : k 2*p 1 = (k 3+k 4+1)*p 2
  supply : k 4*p 2 = (n+1)*p 5+p 3
  transfer : k 5*p 3*p 4 = (k 6+n+1)*p 5
  remove : k 8*p 0*p 6 = 12*p 7
  output : p 6+11*p 7 = n*p 5

set_option maxHeartbeats 800000 in
theorem budget (band : Band k n) (hp : Growth.PositiveSteady k 1 E R p) : Bal k n E R p := by
  have e := Critical.equilibrium_totals one_pos p hp.2
  have q (i) : velocity k 1 E R p i = 0 := hp.2 i
  have a := q 0
  have t := q 2
  have d := q 3
  have c := q 5
  have y := q 6
  have h := q 7
  simp only [velocity,envz_field,band.a,band.b,band.j,band.rev,band.cat] at a t d c y h
  norm_num at a t d c y h
  refine ⟨congrFun e 0,congrFun e 1,?_,?_,?_,?_,?_,?_⟩ <;> linarith

end Wide
#print axioms Wide.budget
end
end GlobalEnvZ.Crossing.Net
