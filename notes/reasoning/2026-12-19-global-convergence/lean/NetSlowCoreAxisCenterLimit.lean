import NetSlowCoreAxisCenterGlobal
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



def centerSlope (P : ℝ) := P*(4+4*P)*(1+P^4)
def centerLimit (P : ℝ) := P*(P*(P+P^2)*P^2)+centerSlope P

theorem center_slope (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (w : ExchangeWindow k P) (o : k 10 ≤ P) :
    centerGain k m*(k 9+k 10) ≤ k 8*centerSlope P := by
  have p := zero_lt_one.trans_le w.unit
  have d := add_pos (hk 9) (hk 10)
  have f := add_pos_of_pos_of_nonneg (add_pos (hk 3) (hk 4)) hm
  have bound : exchangeGain k m ≤ 2*P := by
    apply (div_le_iff₀ f).mpr
    linarith only [w.cd,mul_pos p (hk 4),mul_nonneg p.le hm]
  have c : centerCost k m ≤ 4+4*P := by unfold centerCost; linarith only [bound]
  have y := (div_le_iff₀ d).mpr (setpoint_upper hk w)
  have z := mul_le_mul (mul_le_mul o c (center_pos hk hm).1.le p.le)
    (add_le_add (le_refl (1:ℝ)) y)
    (add_nonneg zero_le_one (div_pos (mul_pos (hk 8) (Growth.Y_pos hk)) d).le) (by positivity)
  have eq : Critical.β k*(k 9+k 10) = k 10 := div_mul_cancel₀ _ d.ne'
  unfold centerGain centerSlope
  linarith only [mul_le_mul_of_nonneg_left z (hk 8).le,
    congrArg (fun x => k 8*x*centerCost k m*(1+k 8*Growth.Y k/(k 9+k 10))) eq]

theorem center_failure (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (w : ExchangeWindow k P) (o : k 10 ≤ P) (bad : ¬ Cut.ClassGlobal k m E R) :
    m*(k 9+k 10) ≤ k 8*E*centerLimit P := by
  have p := zero_lt_one.trans_le w.unit
  have n := hk 8
  rcases hm.eq_or_lt with e|g
  · rw [← e,zero_mul]
    unfold centerLimit centerSlope
    positivity
  have y := Growth.Y_pos hk
  have d := add_pos (hk 9) (hk 10)
  have f : k 4/Growth.Y k*(k 9+k 10) ≤ k 8*(P*(P*(P+P^2)*P^2)) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ y]
    linarith only [mul_le_mul w.f (setpoint_reverse hk w o) d.le p.le]
  have h := le_of_not_gt fun h => bad (center_global hk g he hr h)
  unfold centerLimit
  linarith only [mul_le_mul_of_nonneg_right h d.le,mul_le_mul_of_nonneg_right f he.le,
    mul_le_mul_of_nonneg_right (center_slope hk hm w o) he.le]

#print axioms center_slope
#print axioms center_failure

end
end GlobalEnvZ.Crossing.Net.SlowCore
