import NetRemainder
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Wide
open MeasureTheory
variable {n : ℝ}

def Four (x c u y d n q f : ℝ) :=
  let U := u-1/(4*c)*q^2
  0 < x ∧ 0 < c ∧ 0 < U ∧
  0 ≤ y-1/(4*x)*d^2-1/(4*c)*n^2-1/(4*U)*(f+2*(1/(4*c))*n*q)^2

theorem four {x c u y d n q f : ℝ} (test : Four x c u y d n q f) (X Y U C : ℝ) :
    0 ≤ x*X^2+c*C^2+u*U^2+y*Y^2-d*X*Y-n*Y*C-q*U*C-f*U*Y := by
  obtain ⟨px,pc,pu,py⟩ := test
  linarith only [pivot px X (d*Y),pivot pc C (n*Y+q*U),
    pivot pu U ((f+2*(1/(4*c))*n*q)*Y),mul_nonneg py (sq_nonneg Y)]

def medium (r X Y U C : ℝ) :=
  (8-1/4-64/90-2/20)*X^2+(5/2+3*r)*C^2+(3/2-2/60)*U^2+(2-3/120-21/400*8-1/500)*Y^2-
    2*X*Y-2*Y*C-(3/2-3*r)*U*C-3/2*U*Y

theorem ends {r : ℝ} (hr : r = 0 ∨ r = 3) (X Y U C : ℝ) :
    0 ≤ medium r X Y U C := by
  unfold medium
  apply four
  rcases hr with rfl|rfl <;> norm_num [Four]

theorem panel {r : ℝ} (lr : 0 ≤ r) (ur : r ≤ 3) (X Y U C : ℝ) :
    0 ≤ medium r X Y U C := by
  have l := mul_nonneg (sub_nonneg.mpr ur) (ends (Or.inl rfl) X Y U C)
  have u := mul_nonneg lr (ends (Or.inr rfl) X Y U C)
  unfold medium at l u ⊢
  linarith only [l,u]

def rapid (X Y U D : ℝ) :=
  (11-1/4-121/90-3/20)*X^2+37/8*D^2+485/100*U^2+(29/10-21/400*11-1/500)*Y^2-
    3*X*Y-6*Y*D-0*U*D-0*U*Y

theorem steep (X Y U D : ℝ) : 0 ≤ rapid X Y U D := by
  unfold rapid
  apply four
  norm_num [Four]

theorem mixed {s : ℝ} (ls : -1 ≤ s) (us : s ≤ 1) (P C U : ℝ) :
    s*P*C ≤ 1/2*P^2+1/2*C^2 ∧ s*P*C-P*U ≤ 1/2*P^2+C^2+U^2 := by
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr us) (sub_nonneg.mpr ls)) (sq_nonneg C)
  constructor
  · linarith only [sq_nonneg (P-s*C),h]
  · linarith only [sq_nonneg (P-2*s*C),sq_nonneg (P+2*U),h]

#print axioms steep
end Wide
#print axioms Wide.panel
end
end GlobalEnvZ.Crossing.Net
