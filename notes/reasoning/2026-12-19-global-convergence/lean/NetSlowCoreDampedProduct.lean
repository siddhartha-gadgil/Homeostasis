import NetSlowCoreAdjustUniform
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


/-- Compare the clipped sensor multiplier with the actual concentration. -/
theorem clipped_sensor (pm : 0 < M) (pa : 0 < a) (px : -1 ≤ s) (up : s ≤ 1)
    (nn : 0 ≤ a+M*s) (hp : p = min 2 (a/M)) :
    0 ≤ s+p ∧ s+p ≤ 3 ∧ a*(s+p) ≤ 3*(a+M*s) := by
  rcases le_total 2 (a/M) with h|h
  · rw [hp,min_eq_left h]
    have lo := (le_div_iff₀ pm).mp h
    refine ⟨by linarith,by linarith,?_⟩
    rcases le_total 0 s with n|n
    · linarith only [mul_le_mul_of_nonneg_left up pa.le,mul_nonneg pm.le n]
    linarith only [mul_le_mul_of_nonneg_right lo (neg_nonneg.mpr n),
      mul_le_mul_of_nonneg_left px pm.le,lo,pm]
  rw [hp,min_eq_right h]
  have eq : M*(s+a/M) = a+M*s := by field_simp; ring
  have pos := nonneg_of_mul_nonneg_right (nn.trans eq.ge) pm
  refine ⟨pos,by linarith,?_⟩
  have l := (div_le_iff₀ pm).mp h
  linarith only [mul_le_mul_of_nonneg_right l pos,eq,nn]

/-- Young's inequality absorbs the mixed term in the output-square loss. -/
theorem damped_product {K : ℝ} (pd : 0 < d)
    (pn : 0 ≤ s) (up : s ≤ 3) (comp : a*s ≤ 3*A)
    (large : 3*B ≤ d^2*K*a) (pb : 0 < B) (pk : 0 < K) (Y : ℝ) :
    B*(s*Y) ≤ 3*B*d/2 + d*K*A*Y^2/2 := by
  have cmp : B*s ≤ d^2*K*A := by
    linarith only [mul_le_mul_of_nonneg_right large pn,
      mul_le_mul_of_nonneg_left comp (mul_pos (sq_pos_of_pos pd) pk).le]
  apply le_of_mul_le_mul_left _ pd
  linarith only [mul_le_mul_of_nonneg_right cmp (sq_nonneg Y),
    mul_nonneg (mul_nonneg pb.le pn) (sq_nonneg (Y-d)),
    mul_le_mul_of_nonneg_left up (mul_nonneg pb.le (sq_nonneg d))]

#print axioms clipped_sensor
#print axioms damped_product

end
end GlobalEnvZ.Crossing.Net.SlowCore
