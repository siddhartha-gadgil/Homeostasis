import NetSlowCoreShiftPositive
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



set_option maxHeartbeats 1500000 in
theorem setpoint_reverse (hk : ∀ i, 0 < k i) (w : ExchangeWindow k P)
    (o : k 10 ≤ P) : k 9+k 10 ≤ P*(P+P^2)*P^2*(k 8*Growth.Y k) := by
  have pp := zero_lt_one.trans_le w.unit
  have a := hk 0
  have b := hk 1
  have c := hk 2
  have d := hk 3
  have f := hk 4
  have h := hk 8
  have n := hk 9
  have g := hk 10
  have df : k 3+k 4 ≤ (P+P^2)*k 2 := by
    linarith only [w.dc,w.f,mul_le_mul_of_nonneg_left w.c pp.le]
  have ol : k 10 ≤ P^2*k 4 := by
    linarith only [o,mul_le_mul_of_nonneg_left w.fi pp.le]
  have p := mul_le_mul (mul_le_mul w.ba df (by positivity) (by positivity)) ol g.le (by positivity)
  unfold Growth.Y envzACRValue
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right p (by positivity : 0 ≤ k 8*(k 9+k 10))]

#print axioms setpoint_reverse

end
end GlobalEnvZ.Crossing.Net.SlowCore
