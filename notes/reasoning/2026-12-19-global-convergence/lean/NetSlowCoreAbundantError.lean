import NetSlowCoreAbundantFree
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



def captureError (R : ℝ) (z : Species) := (z 4/R-1)*z 3

theorem capture_error (hr : 0 < R) (hs : Core k m E R S)
    (bound : ∀ z ∈ S, R-z 4 ≤ B*E) (hu : u ∈ S) (hv : v ∈ S)
    (dp : |u 3-v 3| ≤ M) (dr : |u 4-v 4| ≤ M) :
    |captureError R u| ≤ B*E/R*E ∧
    |captureError R u-captureError R v| ≤ (B+1)*E/R*M := by
  have donor (z) (hz : z ∈ S) : |z 3| ≤ E := by
    have n := hs.nonneg z hz
    have e : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (hs.totals z hz) 0
    rw [abs_of_nonneg (n 3)]
    linarith only [e,n 0,n 1,n 2,n 5,n 7]
  have n := hs.nonneg u hu
  have r : u 4+u 5+u 6+u 7 = R := congrFun (hs.totals u hu) 1
  have a : |u 4/R-1| ≤ B*E/R := by
    rw [div_sub_one hr.ne',abs_div,abs_of_pos hr,abs_of_nonpos
      (by linarith only [r,n 5,n 6,n 7] : u 4-R ≤ 0)]
    exact div_le_div_of_nonneg_right (by linarith only [bound u hu]) hr.le
  constructor
  · unfold captureError
    rw [abs_mul]
    exact mul_le_mul a (donor u hu) (abs_nonneg _) ((abs_nonneg _).trans a)
  rw [show captureError R u-captureError R v =
    (u 4/R-1)*(u 3-v 3)+(u 4-v 4)/R*v 3 by unfold captureError; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_div,abs_of_pos hr]
  have b := mul_le_mul a dp (abs_nonneg _) ((abs_nonneg _).trans a)
  have c := mul_le_mul (div_le_div_of_nonneg_right dr hr.le) (donor v hv)
    (abs_nonneg _) (div_nonneg ((abs_nonneg _).trans dr) hr.le)
  exact (add_le_add b c).trans (by right; ring)

#print axioms capture_error
end
end GlobalEnvZ.Crossing.Net.SlowCore
