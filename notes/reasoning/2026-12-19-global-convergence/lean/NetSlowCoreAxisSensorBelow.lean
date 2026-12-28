import NetSlowCoreAxisSensorGlobal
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



theorem scarce_sensor_below (pw : 1 ≤ W) (pl : 0 < l) :
    ∃ ε > 0, ∀ {k : Nine.Rates} {m E R : ℝ} {v : Species},
      (∀ i, 0 < k i) → ExchangeWindow k W → k 10 ≤ W →
      0 < E → 0 < R → 0 < m → Growth.PositiveSteady k m E R v → envzCons v = ![E,R] →
      v 6 ≤ (1-l)*Growth.Y k → k 8*E < ε*(k 9+k 10) → Cut.ClassGlobal k m E R := by
  have p := zero_lt_one.trans_le pw
  obtain ⟨a,pa,floor⟩ := floor_uniform pw
  obtain ⟨b,pb,mid⟩ := interior_stability pw (by positivity : 0 < min l (a/W^4))
  refine ⟨min a b,lt_min pa pb,?_⟩
  intro k m E R v hk w o he hr hm hp tp below dose
  have d := add_pos (hk 9) (hk 10)
  have y := Growth.Y_pos hk
  rcases lt_or_ge (k 8*v 6) (a*(k 9+k 10)) with h|h
  · exact floor hk w o he hr hm.le hp tp
      (dose.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) d.le)) h
  let θ := v 6/Growth.Y k
  have eq : v 6 = θ*Growth.Y k := (div_mul_cancel₀ _ y.ne').symm
  have lo : a/W^4 ≤ θ := by
    apply (div_le_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_right _ d
    have pt : 0 < θ := div_pos (hp.1 6) y
    linarith only [h,mul_le_mul_of_nonneg_left (setpoint_upper hk w) pt.le,
      congrArg (fun u => k 8*u) eq]
  have hi : l ≤ 1-θ := by
    have t : θ ≤ 1-l := (div_le_iff₀ y).mpr below
    linarith only [t]
  exact mid hk w o he hr hm hp tp eq ((min_le_right _ _).trans lo)
    ((min_le_left _ _).trans hi)
    (dose.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) d.le))

#print axioms scarce_sensor_below
end
end GlobalEnvZ.Crossing.Net.SlowCore
