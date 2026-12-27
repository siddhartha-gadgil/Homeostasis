import NetDonorGlobal
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


namespace Fixed
def rates (b : ℝ) : Nine.Rates := ![0.1,0.21,133,1,131,b,1,130,2,1,10]
variable {b : ℝ}
def weights : Weights := ⟨180000,440,460⟩

structure Rows (b : ℝ) (p : Species) : Prop where
  mass : p 0+p 1+p 2+p 3+p 5+p 7 = 3.2
  reg : p 4+p 5+p 6+p 7 = 500
  adp : 1.1*p 0+p 7 = 0.21*p 1
  atp : p 1 = p 2
  supply : 131*p 2 = 131*p 5+p 3
  transfer : b*p 3*p 4 = 132*p 5
  remove : 2*p 0*p 6 = 12*p 7
  output : p 6+p 7 = 130*p 5-10*p 7

set_option maxHeartbeats 1200000 in
theorem rows (hp : Growth.PositiveSteady (rates b) 1 3.2 500 p) : Rows b p := by
  have e := Critical.equilibrium_totals (by norm_num : (0:ℝ) < 1) p hp.2
  have t : p 0+p 1+p 2+p 3+p 5+p 7 = 3.2 := congrFun e 0
  have r : p 4+p 5+p 6+p 7 = 500 := congrFun e 1
  have q (i) : velocity (rates b) 1 3.2 500 p i = 0 := hp.2 i
  have a := q 0
  have z := q 2
  have d := q 3
  have c := q 5
  have y := q 6
  have h := q 7
  norm_num [velocity,envz_field,rates] at a z d c y h
  refine ⟨t,r,?_,?_,?_,?_,?_,?_⟩ <;> norm_num <;> linarith

theorem range (hb : 10 ≤ b) (hp : Growth.PositiveSteady (rates b) 1 3.2 500 p) :
    120 ≤ V p ∧ V p ≤ 140 ∧ 19*p 0 ≤ p 7 ∧
    300*(b*p 3) ≤ 130 ∧ 130 ≤ 500*(b*p 3) ∧ 100*(2*p 0) ≤ 10 ∧ 10 ≤ 700*(2*p 0) := by
  obtain ⟨mass,reg,adp,atp,supply,transfer,remove,output⟩ := rows hp
  have a := hp.1 0
  have z := hp.1 1
  have d := hp.1 3
  have c := hp.1 5
  have y := hp.1 6
  have h := hp.1 7
  norm_num at mass adp
  have r : 340 ≤ p 4 := by linarith
  have bd : 10*p 3 ≤ b*p 3 := mul_le_mul_of_nonneg_right hb d.le
  have q : b*p 3*340 ≤ 132*p 5 := transfer ▸
    mul_le_mul_of_nonneg_left r (by linarith : 0 ≤ b*p 3)
  have low : 120 ≤ p 6+p 7 := by linarith
  have high : p 6+p 7 ≤ 140 := by linarith
  have ya := mul_le_mul_of_nonneg_left (show 114 ≤ p 6 by linarith) a.le
  have yb := mul_le_mul_of_nonneg_left (show p 6 ≤ 140 by linarith) a.le
  have q' := mul_le_mul_of_nonneg_left (show p 4 ≤ 380 by linarith) (by linarith : 0 ≤ b*p 3)
  exact ⟨low,high,by linarith,by linarith,by linarith,by linarith,by linarith⟩

end Fixed
#print axioms Fixed.range
end
end GlobalEnvZ.Crossing.Net
