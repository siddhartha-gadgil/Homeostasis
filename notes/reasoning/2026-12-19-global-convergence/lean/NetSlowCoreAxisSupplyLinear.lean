import NetSlowCoreAxisSupplyDose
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



theorem supply_linear (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (small : k 8*(E+2*(k 1/k 0)*R)*(k 10+k 4) ≤ m*(k 9+k 10)) :
    Cut.ClassGlobal k m E R := by
  have A := hk 0
  have B := hk 1
  have C := hk 2
  have D := hk 3
  have F := hk 4
  have K := hk 8
  have O := hk 10
  have f : supplyRate k m ≤ k 4 := by
    unfold supplyRate
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_pos F D,mul_pos F F,mul_pos F hm]
  have b : k 8*(E+2*(k 1/k 0)*min R (k 4*E/m)) ≤ k 8*(E+2*(k 1/k 0)*R) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))) K.le
  apply supply_dose hk hm he hr
  apply (mul_le_mul b (add_le_add le_rfl f) (by unfold supplyRate; positivity) (by positivity)).trans
  exact small.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hm.le) hm.le)

#print axioms supply_linear

end
end GlobalEnvZ.Crossing.Net.SlowCore
