import NetCorners
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Both
variable {b k : ℝ}
local notation "K" => rates b k
local notation "SteadyAt" => Growth.PositiveSteady K 1 3.2 500 p

structure Motion (b k : ℝ) (x p z v : Species) : Prop where
  sensor : X v = 0.21*Y z-1.21*X z-0.1*z 0
  atp : Y v = 133*X z-135*Y z+U z+130*z 5
  total : U v = 131*Y z-132*U z+130*z 5
  pool : V v = 130*z 5-10*X z+10*z 0-V z
  adp : v 0 = 0.21*Y z+(10.79+k*p 0)*X z-(12.1+k*p 0+k*x 6)*z 0-k*p 0*V z
  complex : v 5 = -(b*x 4)*(U z+z 5)-b*p 3*(V z+z 5)-132*z 5

theorem kinetics (hp : SteadyAt) (hx : x ∈ pool 3.2 500) :
    Motion b k x p (x-p) (velocity K 1 3.2 500 x) := by
  let z := x-p
  let v := velocity K 1 3.2 500 x
  have chain : Chain K 1 0 z v := by simpa using shift K 1 3.2 500 1 0 x p hp
  change Motion b k x p z v
  obtain ⟨s,t,u⟩ := chain
  norm_num [rates] at s t u
  constructor
  · unfold X at s ⊢
    norm_num
    linarith only [s]
  · linarith only [t]
  · linarith only [u]
  · have q := (rows hp).output
    unfold v
    rw [pooled]
    norm_num [net,V,X,z,rates]
    linarith only [q]
  · have q : velocity K 1 3.2 500 p 0 = 0 := hp.2 0
    norm_num [velocity,envz_field,v,z,Y,X,V,rates] at q ⊢
    linarith only [q]
  · have q : v 5 = b*x 4*(-U z-z 5)-b*p 3*(V z+z 5)-(1+130+1)*z 5 :=
      transfer_row (by norm_num) hp hx
    linarith only [q]

end Both
#print axioms Both.kinetics
end
end GlobalEnvZ.Crossing.Net
