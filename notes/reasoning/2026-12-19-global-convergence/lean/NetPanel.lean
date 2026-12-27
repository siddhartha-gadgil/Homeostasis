import NetRemainder
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Wide
open MeasureTheory Both
variable {n : ℝ}

def medium (r X Y U C H : ℝ) :=
  364/1000*H^2+933/100*X^2+(5/2+3*r)*C^2+(3/2-2/60)*U^2+1975/1000*Y^2-
    (-3684/10000)*X*H-21/2500*Y*H-368/100*X*Y-2*Y*C-(3/2-3*r)*U*C-3/2*U*Y

theorem ends {r : ℝ} (hr : r = 0 ∨ r = 3) (X Y U C H : ℝ) :
    0 ≤ medium r X Y U C H := by
  unfold medium
  apply Both.eliminate
  rcases hr with rfl|rfl <;> norm_num [Both.Test]

theorem panel {r : ℝ} (lr : 0 ≤ r) (ur : r ≤ 3) (X Y U C H : ℝ) :
    0 ≤ medium r X Y U C H := by
  have l := mul_nonneg (sub_nonneg.mpr ur) (ends (Or.inl rfl) X Y U C H)
  have u := mul_nonneg lr (ends (Or.inr rfl) X Y U C H)
  unfold medium at l u ⊢
  linarith only [l,u]

def rapid (X Y U D H : ℝ) :=
  364/1000*H^2+1654/100*X^2+37/8*D^2+485/100*U^2+29/10*Y^2-
    (-9684/10000)*X*H-21/2500*Y*H-594/100*X*Y-6*Y*D-0*U*D-0*U*Y

theorem steep (X Y U D H : ℝ) : 0 ≤ rapid X Y U D H := by
  unfold rapid
  apply Both.eliminate
  norm_num [Both.Test]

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
