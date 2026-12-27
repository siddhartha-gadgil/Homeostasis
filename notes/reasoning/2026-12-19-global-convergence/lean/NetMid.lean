import NetFixed
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Fixed
variable {b : ℝ}
theorem moderate (hb : 0.6 ≤ b) (hp : Growth.PositiveSteady (rates b) 1 3.2 500 p) :
    99 ≤ V p ∧ V p ≤ 140 ∧ 15*p 0 ≤ p 7 ∧
    300*(b*p 3) ≤ 130 ∧ 130 ≤ 700*(b*p 3) ∧ 80*(2*p 0) ≤ 10 ∧ 10 ≤ 900*(2*p 0) := by
  obtain ⟨mass,reg,adp,atp,supply,transfer,remove,output⟩ := rows hp
  have a := hp.1 0
  have z := hp.1 1
  have d := hp.1 3
  have c := hp.1 5
  have y := hp.1 6
  have h := hp.1 7
  norm_num at mass adp hb ⊢
  have r : 340 ≤ p 4 := by linarith
  have bd : (3/5)*p 3 ≤ b*p 3 := mul_le_mul_of_nonneg_right hb d.le
  have q : b*p 3*340 ≤ 132*p 5 := transfer ▸
    mul_le_mul_of_nonneg_left r (by linarith : 0 ≤ b*p 3)
  have low : 99 ≤ p 6+p 7 := by linarith
  have high : p 6+p 7 ≤ 140 := by linarith
  have ya := mul_le_mul_of_nonneg_left (show 94 ≤ p 6 by linarith) a.le
  have yb := mul_le_mul_of_nonneg_left (show p 6 ≤ 140 by linarith) a.le
  have q' := mul_le_mul_of_nonneg_left (show p 4 ≤ 410 by linarith) (by linarith : 0 ≤ b*p 3)
  exact ⟨low,high,by linarith,by linarith,by linarith,by linarith,by linarith⟩

end Fixed
#print axioms Fixed.moderate
end
end GlobalEnvZ.Crossing.Net
