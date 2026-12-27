import NetRatio
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Wide
open MeasureTheory Both
variable {n : ℝ}

structure System (k : Nine.Rates) (n : ℝ) (x p z v : Species) : Prop where
  sensor : X v = 21/100*Y z-121/100*X z-1/10*z 0
  atp : Y v = k 2*(X z-Y z)+k 3*(U z-Y z)+n*z 5-Y z
  total : U v = k 4*(Y z-U z)+n*z 5-U z
  pool : V v = n*z 5-10*X z+10*z 0-V z
  adp : v 0 = 21/100*Y z+(1079/100+k 8*p 0)*X z-
    (121/10+k 8*p 0+k 8*x 6)*z 0-k 8*p 0*V z
  complex : v 5 = -(k 5*x 4)*(U z+z 5)-k 5*p 3*(V z+z 5)-(k 6+n+1)*z 5

theorem raw (band : Band k n) (hp : Growth.PositiveSteady k 1 E R p) (hx : x ∈ pool E R) :
    System k n x p (x-p) (velocity k 1 E R x) := by
  let z := x-p
  let v := velocity k 1 E R x
  have chain : Chain k 1 0 z v := by simpa using shift k 1 E R 1 0 x p hp
  change System k n x p z v
  obtain ⟨s,t,u⟩ := chain
  rw [band.a,band.b] at s
  rw [band.j] at t u
  constructor
  · unfold X at s ⊢
    linarith only [s]
  · linarith only [t]
  · linarith only [u]
  · have q := (budget band hp).output
    unfold v
    rw [pooled]
    simp [net,V,X,z,band.j,band.cat]
    linarith only [q]
  · have q : velocity k 1 E R p 0 = 0 := hp.2 0
    norm_num [velocity,envz_field,v,z,Y,X,V,band.a,band.b,band.rev,band.cat] at q ⊢
    linarith only [q]
  · have q : v 5 = k 5*x 4*(-U z-z 5)-k 5*p 3*(V z+z 5)-(k 6+k 7+1)*z 5 :=
      transfer_row one_pos hp hx
    rw [band.j] at q
    linarith only [q]

end Wide
#print axioms Wide.raw
end
end GlobalEnvZ.Crossing.Net
