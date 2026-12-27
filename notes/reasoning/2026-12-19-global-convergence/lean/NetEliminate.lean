import NetAssociation
import NetPivots
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Both
variable {b k : ℝ}
local notation "K" => rates b k
local notation "SteadyAt" => Growth.PositiveSteady K 1 3.2 500 p

def Test (h x c u y l g d n q f : ℝ) :=
  let X := x-1/(4*h)*l^2
  let U := u-1/(4*c)*q^2
  0 < h ∧ 0 < X ∧ 0 < c ∧ 0 < U ∧
  0 ≤ y-1/(4*h)*g^2-1/(4*X)*(d+2*(1/(4*h))*l*g)^2-
    1/(4*c)*n^2-1/(4*U)*(f+2*(1/(4*c))*n*q)^2

theorem eliminate {h x c u y l g d n q f : ℝ} (test : Test h x c u y l g d n q f)
    (X Y U C H : ℝ) :
    0 ≤ h*H^2+x*X^2+c*C^2+u*U^2+y*Y^2-l*X*H-g*Y*H-d*X*Y-n*Y*C-q*U*C-f*U*Y := by
  obtain ⟨ph,px,pc,pu,py⟩ := test
  linarith only [pivot ph H (l*X+g*Y),pivot px X ((d+2*(1/(4*h))*l*g)*Y),
    pivot pc C (n*Y+q*U),pivot pu U ((f+2*(1/(4*c))*n*q)*Y),mul_nonneg py (sq_nonneg Y)]

def slow (a d g w j t r X Y U C H : ℝ) :=
  (12.1*w+j-t)*H^2+(1.21*a-200)*X^2+(17950+200*r)*C^2+132*g*U^2+135*d*Y^2-
    (10.79*w+j-0.1*a)*X*H-0.21*w*Y*H-(0.21*a+133*d)*X*Y-130*d*Y*C-
    (130*g-200*r)*U*C-(d+131*g)*U*Y

def fast (c j X Y U D H : ℝ) :=
  (3530+j)*H^2+217600*X^2+(130+206*c)*D^2+112070*U^2+59400*Y^2-
    (3237+j-18000)*X*H-63*Y*H-96320*X*Y-(57200+131*c)*Y*D-
    (59930-130*c)*U*D-3500*U*Y

end Both
#print axioms Both.eliminate
end
end GlobalEnvZ.Crossing.Net
