import NetSlowCoreDampedUniform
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



def massLimit (P : ℝ) := 4*windowCost P*rateLimit P

set_option maxHeartbeats 1200000 in
theorem damped_reserve (hk : ∀ i, 0 < k i) (w : ExchangeWindow k P)
    (hp : Growth.PositiveSteady k m E R v) (hm : m ≤ 1)
    (big : P^4*(k 9+k 10) ≤ k 8*v 0)
    (qv : mobile v ≤ Q) :
    Growth.Y k ≤ P*Q ∧ (Q ≤ massLimit P*v 0 →
      k 8*v 6 ≤ ((1+P)*massLimit P)*(k 9+k 10)) := by
  have pp := zero_lt_one.trans_le w.unit
  have a := hk 0
  have b := hk 1
  have c := hk 2
  have d := hk 3
  have f := hk 4
  have h := hk 8
  have o := hk 10
  have n := add_pos (hk 9) o
  have pa := hp.1 0
  have l : v 0 ≤ Q ∧ v 7 ≤ Q := by
    unfold mobile at qv
    constructor <;> linarith only [qv,pa,hp.1 1,hp.1 2,hp.1 7]
  constructor
  · apply le_trans _ (l.1.trans (by linarith only [mul_le_mul_of_nonneg_right w.unit (pa.le.trans l.1)] : Q ≤ P*Q))
    unfold Growth.Y envzACRValue
    rw [div_le_iff₀ (by positivity : 0 < k 1*(k 3+k 4)*k 8*k 10)]
    have cd : k 2 ≤ P*(k 3+k 4) := by linarith only [w.cd,mul_pos pp f]
    have fo : k 4 ≤ P^2*k 10 := by linarith only [w.f,mul_le_mul_of_nonneg_left w.oi pp.le]
    have e := mul_le_mul (mul_le_mul w.ab cd c.le (by positivity)) fo f.le (by positivity)
    linarith only [mul_le_mul_of_nonneg_right e n.le,
      mul_le_mul_of_nonneg_right big (by positivity : 0 ≤ k 1*(k 3+k 4)*k 10)]
  intro cap
  have e := hp.2 7
  simp [envz_field] at e
  have bound : k 9+k 10+m ≤ (1+P)*(k 9+k 10) := by
    linarith only [w.oi,hm,mul_pos pp (hk 9)]
  apply le_of_mul_le_mul_left _ pa
  linarith only [e,mul_le_mul bound (l.2.trans cap) (hp.1 7).le (by positivity)]

#print axioms damped_reserve

end
end GlobalEnvZ.Crossing.Net.SlowCore
