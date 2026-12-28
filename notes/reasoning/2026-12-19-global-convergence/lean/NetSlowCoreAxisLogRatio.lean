import NetSlowCoreAxisLogApply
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

def logBase (W : ℝ) := 1/(W+W^2)

theorem log_ratio (hk : ∀ i, 0 < k i) (w : ExchangeWindow k W) :
    let r := k 2/(k 3+k 4)
    logBase W ≤ r ∧ r ≤ W ∧ logBase W/W ≤ Critical.τ k ∧ Critical.τ k ≤ 1 ∧
    k 1*Sensor.ratio k = r*k 4 := by
  have pw := zero_lt_one.trans_le w.unit
  have y := add_pos (hk 3) (hk 4)
  have lo : logBase W ≤ k 2/(k 3+k 4) := by
    unfold logBase
    rw [div_le_div_iff₀ (by positivity) y]
    linarith only [w.dc,w.f,mul_le_mul_of_nonneg_left w.c pw.le]
  refine ⟨lo, (div_le_iff₀ y).mpr ?_, ?_, ?_, ?_⟩
  · linarith only [w.cd,mul_pos pw (hk 4)]
  · rw [div_le_iff₀ pw]
    apply lo.trans
    unfold Critical.τ
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith only [w.cd]) y.le
  · exact (div_le_iff₀ y).mpr (by linarith only [hk 4])
  obtain ⟨h,t,_⟩ := Critical.Copy.identities hk
  rw [h,div_mul_eq_mul_div,eq_div_iff y.ne']
  linear_combination k 2*t

theorem log_balance (hk : ∀ i, 0 < k i) :
    k 1*Sensor.ratio k/k 10*(k 9+k 10) = k 1/k 0*(k 8*Growth.Y k) := by
  have eq := (Critical.Copy.identities hk).2.2
  unfold Critical.β at eq
  have h := hk 0
  have u := hk 10
  have v := hk 9
  field_simp at eq ⊢
  linear_combination -(k 1)*eq

#print axioms log_ratio
#print axioms log_balance
end
end GlobalEnvZ.Crossing.Net.SlowCore
