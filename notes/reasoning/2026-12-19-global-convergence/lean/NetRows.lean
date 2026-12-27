import CrossJoint
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


def X (x : Species) := x 0+x 7
def Y (x : Species) := X x+x 1
def U (x : Species) := Y x+x 2

theorem xt : Test X :=
  ⟨by unfold X; fun_prop,fun _ _ d => (hasDerivAt_pi.mp d 0).add (hasDerivAt_pi.mp d 7)⟩
theorem yt : Test Y :=
  ⟨by unfold Y X; fun_prop,fun z v d => (xt.2 z v d).add (hasDerivAt_pi.mp d 1)⟩
theorem ut : Test U :=
  ⟨by unfold U Y X; fun_prop,fun z v d => (yt.2 z v d).add (hasDerivAt_pi.mp d 2)⟩

structure Chain (k : Nine.Rates) (m b : ℝ) (x v : Species) : Prop where
  first : X v = k 1*(Y x-X x)+k 0*(x 7-X x)-m*X x
  middle : Y v = k 2*(X x-Y x)+k 3*(U x-Y x)+k 7*x 5+b-m*Y x
  last : U v = k 4*(Y x-U x)+k 7*x 5+b-m*U x

theorem shift (k : Nine.Rates) (m E R s d : ℝ) (x p : Species)
    (hp : Growth.PositiveSteady k m E R p) :
    Chain k m (-d*m*E) (s • (x-p)-d • p) (s • velocity k m E R x) := by
  have e : velocity k m E R p = 0 := funext hp.2
  rw [show s • velocity k m E R x =
    s • velocity k m E R x-(s+d) • velocity k m E R p by simp [e]]
  constructor <;> simp [U,Y,X,velocity,envz_field] <;> ring

def net (k : Nine.Rates) (x : Species) := k 7*x 5-k 10*x 7

theorem pooled (k : Nine.Rates) (m E R : ℝ) (x : Species) :
    V (velocity k m E R x) = net k x-m*V x := by
  simp [velocity,envz_field,V,net]; ring

#print axioms shift
end
end GlobalEnvZ.Crossing.Net
