import NetSlowCoreDampedGlobal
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



open Real
variable {X : ℝ}

/-- The binding error created by shifting both output coordinates by l
costs at most half the free-sensor square. -/
theorem shift_square (py : 0 < y) (ps : 0 < s) (pl : 0 < l)
    (lp : l ≤ p) (la : 3*l ≤ a) (nx : 0 ≤ a+X) :
    -(l*X*(s-y)/y)-a*p*(s-y)^2/(y*s) ≤ X^2/2 := by
  have ap : 0 ≤ a := by linarith
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lp ap) (sq_nonneg (s-y))
  have g := mul_le_mul_of_nonneg_right la (mul_nonneg pl.le (sq_nonneg (s-y)))
  have e : -(l*X*(s-y))*s-a*p*(s-y)^2 ≤ X^2*y*s/2 := by
    rcases le_total s y with r|r
    · linarith only [h,g,sq_nonneg (X*s+l*(s-y)),
        mul_nonneg (mul_nonneg (sq_nonneg X) ps.le) (sub_nonneg.mpr r),
        mul_nonneg (sq_nonneg l) (sq_nonneg (s-y))]
    have f := mul_nonneg nx (mul_nonneg pl.le (sq_nonneg (s-y)))
    rcases le_total (2*l) (-X) with q|q
    · have rx : 0 ≤ -X := by linarith
      linarith only [h,f,mul_le_mul_of_nonneg_right q (mul_nonneg rx (mul_pos py ps).le),
        mul_nonneg (mul_nonneg pl.le rx) (sq_nonneg y)]
    have extra := mul_nonneg (show 0 ≤ a+X-l by linarith) (mul_nonneg pl.le (sq_nonneg (s-y)))
    linarith only [h,g,extra,sq_nonneg (X*y+l*(s-y)),
      mul_nonneg (mul_nonneg (sq_nonneg X) py.le) (sub_nonneg.mpr r),
      mul_nonneg (sq_nonneg l) (sq_nonneg (s-y))]
  apply le_of_mul_le_mul_right _ (mul_pos py ps)
  field_simp
  linarith only [e]

theorem shift_log (py : 0 < y) (ps : 0 < s) (yb : y ≤ B) (sb : s ≤ B) :
    (s-y)^2/B ≤ (s-y)*(log s-log y) := by
  apply (div_le_iff₀ (py.trans_le yb)).mpr
  have pos : 0 ≤ (s-y)*(log s-log y) := by
    linarith only [log_gap py ps,log_gap ps py]
  rcases le_total y s with h|h
  · linarith only [mul_le_mul_of_nonneg_left (log_gap py ps) (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_left sb pos]
  linarith only [mul_le_mul_of_nonneg_left (log_gap ps py) (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_left yb pos]

#print axioms shift_square
#print axioms shift_log

end
end GlobalEnvZ.Crossing.Net.SlowCore
