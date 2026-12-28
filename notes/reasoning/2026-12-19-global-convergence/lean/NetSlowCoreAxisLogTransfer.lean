import NetSlowCoreAxisLogUpstream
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



theorem transfer_peak {J V dq dv dD : ℝ}
    (nq : 0 ≤ q) (pj : 0 < J) (pl : 2/J ≤ L) (pe : 0 ≤ ε)
    (slope : dD ≤ q-a*z+ε) (row : |dq-J*(V-q)| ≤ ε)
    (slow : V ≤ q → -ε ≤ dv)
    (peak : (q ≤ V ∧ dD+2/J*dq-L*dq = 0) ∨
      (V ≤ q ∧ dD+2/J*dq-L*dv = 0)) :
    a*z ≤ 2*min q V+(1+2*L)*ε := by
  have p : 0 < 2/J := by positivity
  have r := mul_nonneg (p.le.trans pl) pe
  have s := mul_le_mul_of_nonneg_right pl pe
  rcases peak with ⟨h,e⟩|⟨h,e⟩
  · rw [min_eq_left h]
    have t : -ε ≤ dq := by
      linarith only [abs_le.mp row,mul_nonneg pj.le (sub_nonneg.mpr h)]
    linarith only [slope,e,mul_le_mul_of_nonneg_left t (sub_nonneg.mpr pl),
      r,mul_nonneg p.le pe,nq]
  rw [min_eq_right h]
  have u := mul_le_mul_of_nonneg_left (abs_le.mp row).2 p.le
  rw [mul_sub,← mul_assoc,div_mul_cancel₀ _ pj.ne'] at u
  linarith only [slope,e,u,s,mul_le_mul_of_nonneg_left (slow h) (p.le.trans pl),
    nq]

#print axioms transfer_peak
end
end GlobalEnvZ.Crossing.Net.SlowCore
