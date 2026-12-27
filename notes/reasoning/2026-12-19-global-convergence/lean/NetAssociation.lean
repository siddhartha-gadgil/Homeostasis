import NetReserve
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Both
def rates (b k : ℝ) : Nine.Rates := ![0.1,0.21,133,1,131,b,1,130,k,1,10]
variable {b k : ℝ}

structure Rows (b k : ℝ) (p : Species) : Prop where
  mass : p 0+p 1+p 2+p 3+p 5+p 7 = 3.2
  reg : p 4+p 5+p 6+p 7 = 500
  adp : 1.1*p 0+p 7 = 0.21*p 1
  atp : p 1 = p 2
  supply : 131*p 2 = 131*p 5+p 3
  transfer : b*p 3*p 4 = 132*p 5
  remove : k*p 0*p 6 = 12*p 7
  output : p 6+p 7 = 130*p 5-10*p 7

set_option maxHeartbeats 1200000 in
theorem rows (hp : Growth.PositiveSteady (rates b k) 1 3.2 500 p) : Rows b k p := by
  have e := Critical.equilibrium_totals (by norm_num : (0:ℝ) < 1) p hp.2
  have t : p 0+p 1+p 2+p 3+p 5+p 7 = 3.2 := congrFun e 0
  have r : p 4+p 5+p 6+p 7 = 500 := congrFun e 1
  have q (i) : velocity (rates b k) 1 3.2 500 p i = 0 := hp.2 i
  have a := q 0
  have z := q 2
  have d := q 3
  have c := q 5
  have y := q 6
  have h := q 7
  norm_num [velocity,envz_field,rates] at a z d c y h
  refine ⟨t,r,?_,?_,?_,?_,?_,?_⟩ <;> norm_num <;> linarith


theorem limits (hb : 0 < b) (hp : Growth.PositiveSteady (rates b k) 1 3.2 500 p) :
    b*p 3 ≤ 1 ∧ (1/20 ≤ k*p 0 → b*500 ≤ 2) ∧
    (3/5 ≤ b → 300*(b*p 3) ≤ 130 ∧ 130 ≤ 700*(b*p 3) ∧ 99 ≤ V p) ∧
    (10 ≤ b → 120 ≤ V p ∧ V p ≤ 140) := by
  obtain ⟨mass,reg,adp,atp,supply,transfer,remove,output⟩ := rows hp
  have a := hp.1 0
  have z := hp.1 1
  have d := hp.1 3
  have c := hp.1 5
  have y := hp.1 6
  have h := hp.1 7
  norm_num at mass adp
  have r : 340 ≤ p 4 := by linarith
  have q := mul_le_mul_of_nonneg_left r (mul_pos hb d).le
  have high : p 6+p 7 ≤ 140 := by linarith
  refine ⟨by linarith,?_,?_,?_⟩
  · intro l
    have u := mul_le_mul_of_nonneg_right l y.le
    apply le_of_mul_le_mul_right _ d
    linarith
  · intro l
    have bd := mul_le_mul_of_nonneg_right l d.le
    have low : p 6+p 7 ≥ 99 := by linarith
    have q' := mul_le_mul_of_nonneg_left (show p 4 ≤ 410 by linarith) (mul_pos hb d).le
    exact ⟨by linarith,by linarith,low⟩
  · intro l
    have bd := mul_le_mul_of_nonneg_right l d.le
    exact ⟨by unfold V; linarith,high⟩

end Both
#print axioms Both.limits
end
end GlobalEnvZ.Crossing.Net
