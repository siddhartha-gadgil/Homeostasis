import NetSlowCoreShiftRange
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

theorem shifted_log_bound (pa : 0 < a) (lo : a ≤ 6*y) (ls : a ≤ 6*s) :
    a*|log s-log y| ≤ 6*|s-y| := by
  have py : 0 < y := by linarith
  have ps : 0 < s := by linarith
  rw [← abs_of_pos pa,← abs_mul]
  apply abs_le.mpr
  constructor
  · by_cases h : 0 ≤ log s-log y
    · linarith only [mul_nonneg pa.le h,abs_nonneg (s-y)]
    linarith only [mul_le_mul_of_nonpos_right ls (le_of_not_ge h),log_gap py ps,neg_le_abs (s-y)]
  by_cases h : 0 ≤ log s-log y
  · linarith only [mul_le_mul_of_nonneg_right lo h,log_gap ps py,le_abs_self (s-y)]
  linarith only [mul_nonpos_of_nonneg_of_nonpos pa.le (le_of_not_ge h),abs_nonneg (s-y)]

set_option maxHeartbeats 1300000 in
theorem regular_feed_bound (hk : ∀ i, 0 < k i) (pa : 0 < v 0)
    (box : SafeRange v u B) (inv : 1 ≤ T*(k 8*v 0)) (oi : 1 ≤ T*k 10)
    (bh : |(u-v) 7| ≤ Z) (bu : |Cut.total (u-v)| ≤ Z) :
    |regularFeed k (v 0/3) v (u-v)/k 8| ≤ 18*T*Z := by
  let y := v 6+v 0/3+(u-v) 6
  let s := v 6+v 0/3+Cut.total (u-v)
  obtain ⟨ly,ls,⟨⟨py,_⟩,⟨ps,_⟩⟩⟩ := box
  change 0 < y at py
  change 0 < s at ps
  have h8 := hk 8
  have h10 := hk 10
  have zn := (abs_nonneg _).trans bh
  have pt := pos_of_mul_pos_left (zero_lt_one.trans_le oi) h10.le
  have g := shifted_log_bound (y := y) (s := s) pa ly ls
  have e : s-y = (u-v) 7 := by unfold s y Cut.total; ring
  rw [e] at g
  have lg : |log s-log y| ≤ 6*T*Z*k 8 := by
    apply le_of_mul_le_mul_left _ pa
    linarith only [g,bh,mul_le_mul_of_nonneg_right inv zn]
  have hg : |(u-v) 7/y| ≤ 6*T*Z*k 8 := by
    rw [abs_div,abs_of_pos (show 0 < y from py),div_le_iff₀ py]
    have l : v 0 ≤ 6*y := ly
    linarith only [bh,mul_le_mul_of_nonneg_right inv zn,
      mul_le_mul_of_nonneg_right l (mul_nonneg (mul_pos pt h8).le zn)]
  have ug : |ratio k v*((s-(v 6+v 0/3))/s)| ≤ 6*T*Z*k 8 := by
    rw [show s-(v 6+v 0/3) = Cut.total (u-v) from add_sub_cancel_left _ _,
      abs_mul,abs_of_pos (show 0 < ratio k v by unfold ratio; positivity),
      abs_div,abs_of_pos (show 0 < s from ps)]
    unfold ratio
    rw [div_mul_div_comm,div_le_iff₀ (mul_pos h10 ps)]
    have l : v 0 ≤ 6*s := ls
    linarith only [mul_le_mul_of_nonneg_left bu (mul_pos h8 pa).le,
      mul_le_mul_of_nonneg_right l (mul_nonneg h8.le zn),
      mul_le_mul_of_nonneg_right oi (show 0 ≤ k 8*s*Z from mul_nonneg (mul_pos h8 ps).le zn)]
  rw [abs_div,abs_of_pos h8,div_le_iff₀ h8]
  unfold regularFeed marginal
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  unfold s y at lg
  unfold y at hg
  unfold s at ug
  linarith only [lg,hg,ug]

#print axioms regular_feed_bound

end
end GlobalEnvZ.Crossing.Net.SlowCore
