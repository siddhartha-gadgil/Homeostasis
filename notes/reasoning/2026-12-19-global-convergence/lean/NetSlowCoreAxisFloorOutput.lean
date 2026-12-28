import NetSlowCoreAxisFloorFlux
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}

variable {e h Y P U s : ℝ}



theorem floor_output (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (fast : d*E ≤ 8*(k 7*v 5)) (slow : m*(k 9+k 10) ≤ k 8*E*B) :
    d*(k 9+k 10) ≤ 8*(k 10+m+B)*(k 8*v 6) := by
  have h := hp.2 7
  have y := hp.2 6
  simp [envz_field] at h y
  have n := hp.1
  have t : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun tp 0
  have a : v 0 ≤ E := by linarith only [t,n 1,n 2,n 3,n 5,n 7]
  have cap : (k 9+k 10)*v 7 ≤ k 8*E*v 6 := by
    linarith only [h,mul_nonneg hm (n 7).le,mul_le_mul_of_nonneg_left a (mul_pos (hk 8) (n 6)).le]
  have l := add_pos (hk 9) (hk 10)
  have u : k 7*v 5 = (k 10+m)*v 7+m*v 6 := by linarith only [h,y]
  apply le_of_mul_le_mul_left _ he
  rw [u] at fast
  linarith only [mul_le_mul_of_nonneg_right fast l.le,
    mul_le_mul_of_nonneg_left cap (add_nonneg (hk 10).le hm),
    mul_le_mul_of_nonneg_right slow (n 6).le]

#print axioms floor_output

end
end GlobalEnvZ.Crossing.Net.SlowCore
