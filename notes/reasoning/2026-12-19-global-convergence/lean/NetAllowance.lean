import NetKinetics
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Both
variable {b k : ℝ}
local notation "K" => rates b k
local notation "SteadyAt" => Growth.PositiveSteady K 1 3.2 500 p

def power (L : Lin) (a d g w c : ℝ) (z v : Species) :=
  V z*V v+c*(L z*L v)+w*(z 0*v 0)+1/8*(V z*V z)+
    a*(X z*X v)+d*(Y z*Y v)+g*(U z*U v)

def Safe (j t : ℝ) := (j = 10 ∧ t = 0) ∨ (0 ≤ j ∧ j ≤ 20 ∧ t = 100)

theorem allowance {s j t : ℝ} (ls : -130 ≤ s) (us : s ≤ 130) (hj : Safe j t)
    (P C X A : ℝ) :
    s*P*C-10*P*X+(10-j)*P*A ≤ 7/8*P^2+8450*C^2+200*X^2+t*A^2 := by
  have sc : s*P*C ≤ 1/2*P^2+8450*C^2 := by
    linarith only [sq_nonneg (P-s*C),mul_nonneg (mul_nonneg
      (sub_nonneg.mpr us) (sub_nonneg.mpr ls)) (sq_nonneg C)]
  have h : (10-j)*P*A ≤ 1/4*P^2+t*A^2 := by
    rcases hj with ⟨rfl,rfl⟩|⟨lo,hi,rfl⟩
    · linarith only [sq_nonneg P]
    linarith only [sq_nonneg (P-2*(10-j)*A),
      mul_nonneg (mul_nonneg lo (sub_nonneg.mpr hi)) (sq_nonneg A)]
  linarith only [sc,h,sq_nonneg (P+40*X)]

end Both
#print axioms Both.allowance
end
end GlobalEnvZ.Crossing.Net
