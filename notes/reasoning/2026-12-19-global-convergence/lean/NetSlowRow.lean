import NetSlow
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


namespace Fixed
variable {b : ℝ}

theorem controls (hb : 0 < b) (hp : Growth.PositiveSteady (rates b) 1 3.2 500 p) :
    -130 ≤ 130-200*(b*p 3) ∧ 130-200*(b*p 3) ≤ 130 ∧
    -10 ≤ 32*p 0-10 ∧ 32*p 0-10 ≤ 10 := by
  obtain ⟨mass,reg,adp,atp,supply,transfer,_,output⟩ := rows hp
  have a := hp.1 0
  have z := hp.1 1
  have d := hp.1 3
  have c := hp.1 5
  have h := hp.1 7
  norm_num at mass adp
  have r : 340 ≤ p 4 := by linarith
  have pd := mul_pos hb d
  have q := mul_le_mul_of_nonneg_left r pd.le
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

set_option maxHeartbeats 800000 in
theorem slow_row (hb : 0 < b) (ub : b ≤ 3/5)
    (hp : Growth.PositiveSteady (rates b) 1 3.2 500 p)
    (hx : x ∈ pool 3.2 500) (ly : x 6 ≤ 160) :
    let z := x-p
    let v := velocity (rates b) 1 3.2 500 x
    V z*V v+200*(z 5*v 5)+16*(z 7*v 7)+3/16*(V z*V z)+
      18000*(X z*X v)+90*(Y z*Y v)+75*(U z*U v) ≤ 0 := by
  intro z v
  have row : Chain (rates b) 1 0 z v := by simpa using shift (rates b) 1 3.2 500 1 0 x p hp
  have a : v 5 = b*x 4*(-U z-z 5)-b*p 3*(V z+z 5)-(1+130+1)*z 5 :=
    transfer_row (by norm_num) hp hx
  have h : v 7 = 2*x 6*(X z-z 7)+2*p 0*(V z-z 7)-12*z 7 := by
    have q : velocity (rates b) 1 3.2 500 p 7 = 0 := hp.2 7
    norm_num [velocity,envz_field,v,z,X,V,rates] at q ⊢
    linarith only [q]
  have vp : V v = 130*z 5-10*z 7-V z := by
    have q := (rows hp).output
    unfold v
    rw [pooled]
    norm_num [net,V,z,rates]
    linarith only [q]
  have nn : ∀ i, 0 ≤ x i := hx.1
  have rx : x 4+x 5+x 6+x 7 = 500 := congrFun hx.2 1
  have q := slow_box (mul_nonneg hb.le (nn 4))
    (show b*x 4 ≤ 300 by linarith only [mul_le_mul_of_nonneg_right ub (nn 4),rx,nn 5,nn 6,nn 7])
    (nn 6) ly (X z) (Y z) (U z) (z 5) (z 7)
  obtain ⟨ls,us,lt,ut⟩ := controls hb hp
  have w := cross ls us lt ut (V z) (z 5) (z 7)
  rw [vp,a,h,row.first,row.middle,row.last]
  norm_num [rates]
  unfold slowForm at q
  linarith only [w,q,mul_nonneg (mul_pos hb (hp.1 3)).le (sq_nonneg (z 5)),
    mul_nonneg (hp.1 0).le (sq_nonneg (z 7))]

end Fixed
#print axioms Fixed.slow_row
end
end GlobalEnvZ.Crossing.Net
