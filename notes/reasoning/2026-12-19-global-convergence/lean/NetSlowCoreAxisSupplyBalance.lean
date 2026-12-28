import NetSlowCoreAxisSupplySensor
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



set_option maxHeartbeats 2000000 in
theorem supply_balance (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hp : Growth.PositiveSteady k m E R v)
    (bound : 2*k 2*k 4*s ≤ (m+k 10)*(k 3+k 4+m)) :
    2*k 1*s*(k 8*v 6) < (k 0+m)*(k 9+k 10+m)+m*(k 8*v 6) := by
  have a := hp.2 0
  have t := hp.2 2
  have h := hp.2 7
  have i := hp.2 3
  have j := hp.2 5
  have y := hp.2 6
  simp [envz_field] at a t h i j y
  have n := hp.1
  have d := add_pos (add_pos (hk 3) (hk 4)) hm
  have l := add_pos (add_pos (hk 9) (hk 10)) hm
  have u : (m+k 10)*v 7 < k 4*v 2 := by
    linarith only [h,i,j,y,mul_pos hm (n 3),mul_pos hm (n 5),mul_pos hm (n 6)]
  have b : 2*s*v 7 < v 1 := by
    apply lt_of_mul_lt_mul_left _ (mul_pos (hk 2) (hk 4)).le
    linarith only [mul_le_mul_of_nonneg_right bound (n 7).le,mul_lt_mul_of_pos_left u d,
      congrArg (fun x => k 4*x) t]
  have x : (k 0+m)*v 0 + m*v 7 = k 1*v 1 := by linarith only [a,h]
  have e : k 8*v 6*v 0 = (k 9+k 10+m)*v 7 := by linarith only [h]
  apply lt_of_mul_lt_mul_left _ (n 0).le
  linarith only [mul_lt_mul_of_pos_left b (mul_pos (hk 1) l),
    congrArg (fun x => (k 9+k 10+m)*x) x,congrArg (fun x => (2*k 1*s-m)*x) e]

#print axioms supply_balance

end
end GlobalEnvZ.Crossing.Net.SlowCore
