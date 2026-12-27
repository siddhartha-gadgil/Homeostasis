import NetJoint
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


def Pivots (h x c u y l d n q f : ℝ) :=
  let X := x-1/(4*h)*l^2
  let U := u-1/(4*c)*q^2
  0 < h ∧ 0 < X ∧ 0 < c ∧ 0 < U ∧
  0 ≤ y-1/(4*X)*d^2-1/(4*c)*n^2-1/(4*U)*(f+2*(1/(4*c))*n*q)^2

theorem pivot {a : ℝ} (ha : 0 < a) (x b : ℝ) :
    0 ≤ a*x^2-b*x+1/(4*a)*b^2 := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*a by positivity)
  convert sq_nonneg (2*a*x-b) using 1
  field_simp
  ring

theorem five {h x c u y l d n q f : ℝ} (test : Pivots h x c u y l d n q f)
    (X Y U C H : ℝ) :
    0 ≤ h*H^2+x*X^2+c*C^2+u*U^2+y*Y^2-l*X*H-d*X*Y-n*Y*C-q*U*C-f*U*Y := by
  obtain ⟨ph,px,pc,pu,py⟩ := test
  linarith only [pivot ph H (l*X),pivot px X (d*Y),pivot pc C (n*Y+q*U),
    pivot pu U ((f+2*(1/(4*c))*n*q)*Y),mul_nonneg py (sq_nonneg Y)]

def Check (a : Prices k p) (m : ℝ) (b : Weights) (r y : ℝ) :=
  Pivots (a.last m+a.h*k 8*y) (b.x*(k 0+k 1+m)) (a.first m+a.c*k 5*r)
    (b.u*(k 4+m)) (b.y*(k 2+k 3+m)) (b.x*k 0+a.h*k 8*y) (b.x*k 1+b.y*k 2)
    (b.y*k 7) (b.u*k 7-a.c*k 5*r) (b.y*k 3+b.u*k 4)

theorem vertex {a : Prices k p} {b : Weights} {r y : ℝ} (test : Check a m b r y) :
    Vertex a m b r y := by
  intro X Y U C H
  unfold Check at test
  unfold loss
  linarith only [five test X Y U C H]

#print axioms vertex
end
end GlobalEnvZ.Crossing.Net
