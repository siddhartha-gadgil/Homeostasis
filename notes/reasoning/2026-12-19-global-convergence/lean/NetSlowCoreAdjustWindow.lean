import NetSlowCoreAdjustCost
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


structure ExchangeWindow (k : Nine.Rates) (P : ℝ) : Prop where
  unit : 1 ≤ P
  a : 1 ≤ P*k 0
  b : 1 ≤ P*k 1
  c : 1 ≤ P*k 2
  ab : k 0 ≤ P*k 1
  ba : k 1 ≤ P*k 0
  cd : k 2 ≤ P*k 3
  dc : k 3 ≤ P*k 2
  f : k 4 ≤ P
  fi : 1 ≤ P*k 4
  oi : 1 ≤ P*k 10

def delayLimit (P : ℝ) := P+(1+P)*P+(1+P*(1+P))*P
def outputLimit (P : ℝ) := P+2+P^3

theorem window_delays (hk : ∀ i, 0 < k i) (w : ExchangeWindow k P) :
    P ≤ delayLimit P ∧ delayA k+delayZ k+delayT k ≤ delayLimit P ∧
    1 ≤ delayT k*delayLimit P ∧ 1 ≤ k 10*delayLimit P := by
  have pp := zero_lt_one.trans_le w.unit
  have a : delayA k ≤ P := (div_le_iff₀ (hk 0)).mpr w.a
  have b : k 1*delayA k ≤ P := by
    unfold delayA
    rw [← mul_div_assoc,mul_one]
    exact (div_le_iff₀ (hk 0)).mpr w.ba
  have c : delayZ k ≤ (1+P)*P := by
    apply (div_le_iff₀ (hk 2)).mpr
    linarith only [b,mul_le_mul_of_nonneg_left w.c (by positivity : 0 ≤ 1+P)]
  have d : k 3*delayZ k ≤ P*(1+P) := by
    unfold delayZ
    rw [← mul_div_assoc,div_le_iff₀ (hk 2)]
    linarith only [mul_le_mul_of_nonneg_left b (hk 3).le,
      mul_le_mul_of_nonneg_right w.dc (by positivity : 0 ≤ 1+P)]
  have e : delayT k ≤ (1+P*(1+P))*P := by
    apply (div_le_iff₀ (hk 4)).mpr
    linarith only [d,mul_le_mul_of_nonneg_left w.fi (by positivity : 0 ≤ 1+P*(1+P))]
  have t : P ≤ delayLimit P := le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ (1+P)*P))
    (le_add_of_nonneg_right (by positivity : 0 ≤ (1+P*(1+P))*P))
  refine ⟨t,add_le_add (add_le_add a c) e,?_,?_⟩
  · unfold delayT
    rw [div_mul_eq_mul_div,le_div_iff₀ (hk 4)]
    have z := (delay_pos hk).2.1
    linarith only [w.f,t,mul_nonneg (mul_pos (hk 3) z).le (pp.le.trans t)]
  · linarith only [w.oi,mul_le_mul_of_nonneg_left t (hk 10).le]

theorem window_output (hk : ∀ i, 0 < k i) (w : ExchangeWindow k P)
    (qn : 0 ≤ Q) (large : Growth.Y k ≤ P*Q) :
    1 ≤ outputLimit P ∧ Growth.Y k+Cut.factor k*Q ≤ outputLimit P*Q := by
  have pp := zero_lt_one.trans_le w.unit
  have beta : Critical.β k ≤ 1 := by
    unfold Critical.β
    rw [div_le_iff₀ (add_pos (hk 9) (hk 10))]
    linarith only [hk 9]
  have a : k 2 ≤ P*(k 3+k 4) := by linarith only [w.cd,mul_pos pp (hk 4)]
  have b : k 4 ≤ P^2*k 1 := by linarith only [w.f,mul_le_mul_of_nonneg_left w.b pp.le]
  have r : Sensor.ratio k ≤ P^3 := by
    unfold Sensor.ratio
    rw [div_le_iff₀ (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))]
    linarith only [mul_le_mul a b (hk 4).le ((hk 2).le.trans a)]
  unfold outputLimit Cut.factor
  constructor
  · linarith only [w.unit,pow_pos pp 3]
  linarith only [large,mul_le_mul_of_nonneg_right beta qn,mul_le_mul_of_nonneg_right r qn]

#print axioms window_delays
#print axioms window_output

end
end GlobalEnvZ.Crossing.Net.SlowCore
