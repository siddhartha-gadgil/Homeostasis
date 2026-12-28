import NetSlowCoreThinCumulative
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



def carry (P : ℝ) := P+P^2
def spanCost (P : ℝ) := P+(1+P)*carry P

set_option maxHeartbeats 1500000 in
theorem cumulative_delay (hk : ∀ i, 0 < k i) (w : ExchangeWindow k P)
    (q : Fin 6 → ℝ) (h1 : k 0*(q 1-q 0) ≤ k 1*(q 2-q 1))
    (h2 : k 2*(q 2-q 1) ≤ k 3*(q 3-q 2)+L)
    (h3 : k 4*(q 3-q 2) ≤ L) (nl : 0 ≤ L) :
    q 1-q 0 ≤ spanCost P*L ∧ q 2-q 0 ≤ spanCost P*L ∧ q 3-q 0 ≤ spanCost P*L := by
  have pp := zero_lt_one.trans_le w.unit
  have u : q 3-q 2 ≤ P*L := by
    apply le_of_mul_le_mul_left _ (hk 4)
    linarith only [h3,mul_le_mul_of_nonneg_right w.fi nl]
  have v : q 2-q 1 ≤ carry P*L := by
    apply le_of_mul_le_mul_left _ (hk 2)
    unfold carry
    linarith only [h2,mul_le_mul_of_nonneg_left u (hk 3).le,
      mul_le_mul_of_nonneg_right w.dc (mul_nonneg pp.le nl),mul_le_mul_of_nonneg_right w.c nl]
  have a : q 1-q 0 ≤ P*(carry P*L) := by
    apply le_of_mul_le_mul_left _ (hk 0)
    linarith only [h1,mul_le_mul_of_nonneg_left v (hk 1).le,
      mul_le_mul_of_nonneg_right w.ba (by unfold carry; positivity : 0 ≤ carry P*L)]
  unfold spanCost
  constructor
  · linarith only [a,mul_nonneg pp.le nl,show 0 ≤ carry P*L by unfold carry; positivity]
  constructor <;> linarith only [a,v,u,mul_nonneg pp.le nl]

theorem setpoint_upper (hk : ∀ i, 0 < k i) (w : ExchangeWindow k P) :
    k 8*Growth.Y k ≤ P^4*(k 9+k 10) := by
  have pp := zero_lt_one.trans_le w.unit
  have b := hk 1
  have c := hk 2
  have d := hk 3
  have f := hk 4
  have h := hk 8
  have o := hk 10
  have n := add_pos (hk 9) o
  have cd : k 2 ≤ P*(k 3+k 4) := by linarith only [w.cd,mul_pos pp f]
  have fo : k 4 ≤ P^2*k 10 := by linarith only [w.f,mul_le_mul_of_nonneg_left w.oi pp.le]
  have e := mul_le_mul (mul_le_mul w.ab cd c.le (by positivity)) fo f.le (by positivity)
  unfold Growth.Y envzACRValue
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right e (mul_pos h n).le]

#print axioms cumulative_delay
#print axioms setpoint_upper

end
end GlobalEnvZ.Crossing.Net.SlowCore
