import NetSlowCoreBoundaryWindowFastReserve
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace Fast
variable {q : ℝ}

def weight (t : ℝ) : Six := ![15,81/5,100,100-6*t/5,49*t,22]

set_option maxHeartbeats 2000000 in
theorem contact (h : Regime k E R q) (hm : 0 ≤ m)
    (sa : 4*θ k m*E/5 ≤ v 0) (y : ℝ) (cy : y ≤ 11*E/10) :
    cost k m (k 5*v 4) (k 5*(3*E/20)) (k 8*v 0) (k 8*y) (weight (θ k m)) 3 < 0 := by
  obtain ⟨pt,lt,eq⟩ := fraction h hm
  set t := θ k m
  have a : 4*t*E/5 ≤ v 0 := sa
  have b : 20*t*q ≤ k 8*t*E := by linarith only [mul_le_mul_of_nonneg_left h.removal pt.le]
  have d : 22*k 4-m*(100-6*t/5) ≤ 22*t*q := by
    have low : 0 ≤ m*(1-t) := mul_nonneg hm (sub_nonneg.mpr lt)
    linarith only [low,h.phos,eq,mul_le_mul_of_nonneg_right h.adp (sub_nonneg.mpr lt),hm,
      mul_nonneg hm pt.le]
  have pv : 0 < v 0 := lt_of_lt_of_le (by have := h.sensor; positivity) a
  have neg : k 8*v 0*(81/5-(100-6*t/5)) ≤ -82*(k 8*(4*t*E/5)) := by
    linarith only [mul_le_mul_of_nonneg_left a (h.pos 8).le,
      mul_le_mul_of_nonneg_left lt (mul_pos (h.pos 8) pv).le,
      mul_pos (h.pos 8) pv]
  norm_num [cost,weight]
  linarith only [neg,b,d,mul_le_mul_of_nonneg_left cy (mul_pos (h.pos 8) pt).le,
    mul_le_mul_of_nonneg_right h.diss pt.le,mul_pos pt h.scale]

end Fast

end Window
end Rim
#print axioms Rim.Window.Fast.contact
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
