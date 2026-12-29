import NetSlowCoreBoundaryWindowTest
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

open Expansion
variable {v : Species}

set_option maxHeartbeats 1500000 in
theorem reserve_eq (hm : 0 ≤ m) (he : E ∈ Icc 23 24) (hr : R ∈ Icc 24 25)
    (tv : envzCons v = ![E,R]) (hp : Growth.PositiveSteady rates m E R v) :
    22 ≤ v 4 ∧ 18 ≤ v 0 + m := by
  have a := hp.2 0
  have t := hp.2 2
  have p := hp.2 3
  have c := hp.2 5
  have y := hp.2 6
  have h := hp.2 7
  have e := congrFun tv 0
  have r := congrFun tv 1
  norm_num [rates,envz_field,envzCons] at a t p c y h e r
  have n := hp.1
  have q (i) := mul_nonneg hm (n i).le
  have b : 20*v 1 = v 0+m*(v 0+v 7) := by linarith only [a,h]
  have ts : 20*v 2 ≤ v 0+v 7 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2+m by positivity)
    linarith only [b,t,n 0,n 7]
  have hs : 20*v 7 ≤ v 2 := by linarith only [p,c,y,h,q 3,q 5,q 6,q 7]
  have cs : 20*v 5 ≤ v 2 := by linarith only [p,c,q 3,q 5]
  have small : v 2 ≤ 6/5 := by linarith only [ts,e,he.2,n 1,n 2,n 3,n 5]
  have out : v 6 ≤ 1 := by
    apply le_of_mul_le_mul_left _ (n 0)
    linarith only [y,q 6,ts,hs,cs,n 2]
  have rr : 22 ≤ v 4 := by linarith only [r,hr.1,hs,cs,small,out]
  refine ⟨rr,?_⟩
  have ps : v 3 ≤ 1 := by linarith only [p,q 3,cs,small,mul_le_mul_of_nonneg_left rr (n 3).le]
  by_contra! bad
  have sub : v 0+v 7 ≤ 20 := by linarith only [bad,hm,hs,small]
  linarith only [bad,e,he.1,b,mul_le_mul_of_nonneg_left sub hm,sub,small,ps,cs,hs]

end Window
end Rim
#print axioms Rim.Window.reserve_eq
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
