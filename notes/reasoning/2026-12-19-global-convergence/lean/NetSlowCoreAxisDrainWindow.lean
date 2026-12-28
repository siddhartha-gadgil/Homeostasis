import NetSlowCoreAxisDrainGlobal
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



def drainSpan (P : ℝ) := 4*P^2*(P+P^2)
def drainBound (P : ℝ) := (6+P^3)*(6+P^3+9)

set_option maxHeartbeats 2200000 in
theorem drain_window (hk : ∀ i, 0 < k i) (w : ExchangeWindow k P)
    (pd : 0 < d) (sm : d*drainSpan P ≤ 1) (j : 2*d ≤ k 7) : Drain k d := by
  have p := zero_lt_one.trans_le w.unit
  have b := hk 1
  have c := hk 2
  have f := hk 4
  have y := add_pos (hk 3) f
  have s : 4*d*P ≤ 1 := by
    unfold drainSpan at sm
    have r : P ≤ P^2 := by linarith only [mul_le_mul_of_nonneg_left w.unit p.le]
    linarith only [sm,mul_le_mul_of_nonneg_left r pd.le,
      mul_le_mul_of_nonneg_left w.unit (mul_pos pd (pow_pos p 2)).le,
      mul_pos pd (pow_pos p 4)]
  have upper : k 3+k 4 ≤ (P+P^2)*k 2 := by
    linarith only [w.dc,w.f,mul_le_mul_of_nonneg_left w.c p.le]
  have bound : 4*d*P ≤ k 1*Sensor.ratio k := by
    unfold Sensor.ratio
    rw [← mul_div_assoc,le_div_iff₀ (mul_pos b y)]
    apply le_of_mul_le_mul_left _ p
    unfold drainSpan at sm
    linarith only [mul_le_mul_of_nonneg_right sm (mul_pos b c).le,
      mul_le_mul_of_nonneg_left upper (by positivity : 0 ≤ 4*d*P^2*k 1),
      mul_le_mul_of_nonneg_left w.fi (mul_pos b c).le]
  have a := mul_le_mul_of_nonneg_right w.ba (Critical.coeff hk).1.le
  refine ⟨pd,?_,?_,?_,?_,j⟩
  · apply le_of_mul_le_mul_left _ p
    linarith only [a,bound]
  · linarith only [bound,mul_le_mul_of_nonneg_left w.unit pd.le]
  · apply le_of_mul_le_mul_left _ p
    linarith only [s,w.fi]
  apply le_of_mul_le_mul_left _ p
  linarith only [s,w.oi,mul_pos p pd]

theorem drain_bound (hk : ∀ i, 0 < k i) (w : ExchangeWindow k P) :
    drainFactor k ≤ drainBound P := by
  have pp := zero_lt_one.trans_le w.unit
  have a : k 2 ≤ P*(k 3+k 4) := by linarith only [w.cd,mul_pos pp (hk 4)]
  have b : k 4 ≤ P^2*k 1 := by linarith only [w.f,mul_le_mul_of_nonneg_left w.b pp.le]
  have r : Sensor.ratio k ≤ P^3 := by
    unfold Sensor.ratio
    rw [div_le_iff₀ (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))]
    linarith only [mul_le_mul a b (hk 4).le ((hk 2).le.trans a)]
  have p := (Critical.coeff hk).1
  have t := add_le_add (le_refl (6:ℝ)) r
  unfold drainFactor drainCost drainBound
  exact mul_le_mul t (add_le_add t (le_refl 9)) (by positivity) (by positivity)

#print axioms drain_window
#print axioms drain_bound

end
end GlobalEnvZ.Crossing.Net.SlowCore
