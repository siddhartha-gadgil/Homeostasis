import NetSlowCoreThinOffsetGlobal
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


def reserveCost (P : ℝ) := P*(P+P^2)*P^2*P

theorem reserve_scale (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (w : ExchangeWindow k P)
    (o : k 10 ≤ P) (hp : Growth.PositiveSteady k m E R v) :
    v 0 ≤ reserveCost P*driftWeight k m v*Growth.Y k := by
  have n := add_pos (hk 9) (hk 10)
  have pp := zero_lt_one.trans_le w.unit
  have y := Growth.Y_pos hk
  have e : Critical.β k*(k 9+k 10) = k 10 := div_mul_cancel₀ _ n.ne'
  have p := (Critical.coeff hk).2.2.1
  have a := mul_le_mul_of_nonneg_left (setpoint_reverse hk w o) (mul_pos pp p).le
  have b : 1 ≤ reserveCost P*(k 8*Critical.β k*Growth.Y k) := by
    unfold reserveCost
    linarith only [w.oi,a,congrArg (fun r => P*r) e]
  have r : 0 < reserveCost P := by unfold reserveCost; positivity
  unfold driftWeight
  linarith only [mul_le_mul_of_nonneg_right b (hp.1 0).le,mul_nonneg (mul_nonneg r.le hm) y.le]

def equilibriumCost (P : ℝ) := 1+2*P^4+(1+P)*P*(2+2*P^4)

set_option maxHeartbeats 1600000 in
theorem equilibrium_mobile (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (sm : m ≤ 1)
    (w : ExchangeWindow k P) (hp : Growth.PositiveSteady k m E R v)
    (cap : v 6 ≤ 2*Growth.Y k) :
    mobile v ≤ equilibriumCost P*v 0 := by
  have n := hp.1
  have pp := zero_lt_one.trans_le w.unit
  have e0 := hp.2 0
  have e2 := hp.2 2
  have e7 := hp.2 7
  simp [envz_field] at e0 e2 e7
  have h : v 7 ≤ 2*P^4*v 0 := by
    apply le_of_mul_le_mul_left _ (add_pos (hk 9) (hk 10))
    linarith only [e7,mul_nonneg hm (n 7).le,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap (hk 8).le) (n 0).le,
      mul_le_mul_of_nonneg_right (setpoint_upper hk w) (n 0).le]
  have z : v 1 ≤ P*(2+2*P^4)*v 0 := by
    apply le_of_mul_le_mul_left _ (hk 1)
    linarith only [e0,e7,mul_le_mul_of_nonneg_right sm (add_pos (n 0) (n 7)).le,
      h,mul_le_mul_of_nonneg_right w.ab (n 0).le,
      mul_le_mul_of_nonneg_right w.b (mul_pos (by positivity : 0 < 1+2*P^4) (n 0)).le]
  have t : v 2 ≤ P*v 1 := by
    apply le_of_mul_le_mul_left _ (hk 3)
    linarith only [e2,mul_le_mul_of_nonneg_right w.cd (n 1).le,
      mul_nonneg hm (n 2).le,mul_pos (hk 4) (n 2)]
  unfold mobile equilibriumCost
  linarith only [h,z,t,mul_le_mul_of_nonneg_left z pp.le]

#print axioms reserve_scale
#print axioms equilibrium_mobile
end
end GlobalEnvZ.Crossing.Net.SlowCore
