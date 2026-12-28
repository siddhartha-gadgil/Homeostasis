import NetSlowCoreAxisCenterCore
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


open Critical.Copy Critical.Copy.Center
variable {θ : ℝ}

def centerGain (k : Nine.Rates) (m : ℝ) :=
  k 8*Critical.β k*centerCost k m*(1+k 8*Growth.Y k/(k 9+k 10))

theorem center_pos (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) :
    0 < centerCost k m ∧ 0 < centerGain k m := by
  have c := hk 2
  have d := hk 3
  have f := hk 4
  have h := hk 8
  have n := hk 9
  have o := hk 10
  have y := Growth.Y_pos hk
  have b := (Critical.coeff hk).2.2.1
  unfold centerGain centerCost exchangeGain
  constructor <;> positivity

set_option maxHeartbeats 1600000 in
theorem center_test (hk : ∀ i, 0 < k i) (hm : 0 < m) (hQ : 0 ≤ Q)
    (ht : 0 ≤ θ) (small : centerGain k m*Q < (1-θ)*m) :
    ∃ t B : ℝ, Center.Test k m B θ t ∧ Q*Critical.β k*centerCost k m ≤ B*(1+θ) := by
  have p := add_pos (hk 9) (hk 10)
  have y := mul_pos (hk 8) (Growth.Y_pos hk)
  have b := (Critical.coeff hk).2.2.1
  obtain ⟨c,g⟩ := center_pos hk hm.le
  have r := (mul_nonneg g.le hQ).trans_lt small
  have lt := sub_pos.mp (pos_of_mul_pos_left r hm.le)
  let B := Q*Critical.β k*centerCost k m/(1+θ)
  have eq : B*(1+θ) = Q*Critical.β k*centerCost k m := div_mul_cancel₀ _ (by positivity)
  have ub : k 8*Growth.Y k ≤ k 8*Growth.Y k/(k 9+k 10)*(k 9+k 10+m) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ p]
    linarith only [mul_pos y hm]
  have bal : Center.balanced k m B θ := by
    unfold Center.balanced
    rw [mul_assoc (k 8) B,eq]
    unfold centerGain at small
    have z := mul_nonneg (mul_nonneg (mul_nonneg (hk 8).le hQ) b.le) c.le
    linarith only [mul_lt_mul_of_pos_right small (add_pos p hm),
      mul_le_mul_of_nonneg_left ub z,mul_nonneg r.le (mul_nonneg ht y.le)]
  obtain ⟨t,h⟩ := Center.balance hk hm ht lt bal
  exact ⟨t,B,h,eq.ge⟩

#print axioms center_test

end
end GlobalEnvZ.Crossing.Net.SlowCore
