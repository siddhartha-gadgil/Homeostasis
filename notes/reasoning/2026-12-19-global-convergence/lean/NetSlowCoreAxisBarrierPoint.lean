import NetSlowCoreAxisExtremum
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



def sensorScore (a t D r : ℝ) := r-a*Real.log ((D+t)/t)

theorem sensor_start (pa : 0 < a) (ha : a ≤ 1/4) (pt : 0 < t)
    (n : 0 ≤ D) (sm : D ≤ t) (big : 1/2 < r) :
    1/4 < sensorScore a t D r := by
  have p := div_pos (add_pos_of_nonneg_of_pos n pt) pt
  have b : (D+t)/t ≤ 2 := (div_le_iff₀ pt).mpr (by linarith)
  have h : Real.log ((D+t)/t) ≤ 1 := by linarith only [b,Real.log_le_sub_one_of_pos p]
  unfold sensorScore
  linarith only [big,ha,mul_le_mul_of_nonneg_left h pa.le]

theorem sensor_location (pa : 0 < a) (pt : 0 < t) (n : 0 ≤ D)
    (cap : r ≤ B) (big : 1/4 < sensorScore a t D r) :
    1/4 < r ∧ D ≤ t*Real.exp (B/a) := by
  have p : 1 ≤ (D+t)/t := (le_div_iff₀ pt).mpr (by linarith)
  unfold sensorScore at big
  refine ⟨by linarith only [big,mul_nonneg pa.le (Real.log_nonneg p)],?_⟩
  have h : Real.log ((D+t)/t) ≤ B/a := (le_div_iff₀ pa).mpr (by linarith)
  have u := Real.exp_le_exp.mpr h
  rw [Real.exp_log (zero_lt_one.trans_le p),div_le_iff₀ pt] at u
  linarith only [u,pt]

#print axioms sensor_start
#print axioms sensor_location
end
end GlobalEnvZ.Crossing.Net.SlowCore
