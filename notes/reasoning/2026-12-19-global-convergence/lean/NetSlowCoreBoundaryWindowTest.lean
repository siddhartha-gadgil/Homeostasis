import NetSlowCoreBoundaryWindowCriterion
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

theorem six_tests {P : ℝ} (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    (hy : m = 0 → Growth.Y k < R) (tv : envzCons v = ![E,R])
    (hp : Growth.PositiveSteady k m E R v)
    (pd : 0 < d) (bd : d ≤ β k) (pl : 0 ≤ L) (gain : β k * Growth.Y k ≤ d * L)
    (pp : 0 < P) (feed : k 4 ≤ k 5*P*(1-τ k))
    (room : k 6*R ≤ (k 6+k 7)*(R-L-(1+ratio k+d)*E+P))
    {w : Six} (pw : ∀ i, 0 < w i) (h0 : w 0 ≤ w 2) (h3 : w 3 ≤ w 2+w 4)
    (test : ∀ i, cost k m (k 5*v 4) (k 5*P) (k 8*v 0) (k 8*R) w i < 0) :
    Cut.ClassGlobal k m E R := by
  apply global hk he hr hm hy tv (funext hp.2) pw
  intro S c stock u hu i
  have n := c.nonneg u hu
  refine ⟨k 5*v 4,k 5*u 3,k 8*v 0,k 8*u 6,mul_nonneg (hk 5).le (n 3),
    (mul_pos (hk 8) (hp.1 0)).le,mul_nonneg (hk 8).le (n 6),?_,?_⟩
  · constructor <;> ring
  have b := donor_bound hk he hm c stock pd bd pl gain pp feed room hu
  have r : u 4+u 5+u 6+u 7 = R := congrFun (c.totals _ hu) 1
  have a : u 6 ≤ R := by linarith only [r,n 4,n 5,n 7]
  have e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (hk 5).le) (sub_nonneg.mpr h0)
  have f := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (hk 8).le) (sub_nonneg.mpr h3)
  apply lt_of_le_of_lt _ (test i)
  fin_cases i <;> simp [cost] <;> linarith only [e,f]

end Window
end Rim
#print axioms Rim.Window.six_tests
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
