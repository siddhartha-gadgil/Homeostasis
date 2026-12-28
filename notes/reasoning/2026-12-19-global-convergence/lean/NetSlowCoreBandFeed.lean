import NetSlowCoreBandLoss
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

theorem ratio_bound (pl : 0 < l) (_pa : 0 < a) (py : 0 < y) (low : l ≤ a*y)
    (hh : |h| ≤ M) : |h/y| ≤ a*(M/l) := by
  rw [abs_div,abs_of_pos py,← mul_div_assoc,div_le_div_iff₀ py pl]
  linarith only [mul_le_mul_of_nonneg_right hh pl.le,
    mul_le_mul_of_nonneg_right low ((abs_nonneg h).trans hh)]

theorem log_bound (pl : 0 < l) (pa : 0 < a) (py : 0 < y) (ps : 0 < s)
    (ly : l ≤ a*y) (ls : l ≤ a*s) (hh : |s-y| ≤ M) :
    |log s-log y| ≤ a*(M/l) := by
  apply abs_le.mpr
  constructor
  · have b := (abs_le.mp (ratio_bound pl pa ps ls hh)).1
    apply b.trans
    exact (div_le_iff₀' ps).mpr (log_gap py ps)
  have b := (abs_le.mp (ratio_bound pl pa py ly hh)).2
  exact le_trans ((le_div_iff₀ py).mpr (by linarith only [log_gap ps py])) b

theorem dev_bounds (z : Species) (mx : deviation z = M^2) (pm : 0 ≤ M) :
    |z 0| ≤ M ∧ |z 1| ≤ M ∧ |z 2| ≤ M ∧ |z 7| ≤ M ∧ |Cut.total z| ≤ M := by
  have le (x : ℝ) (h : x^2 ≤ M^2) : |x| ≤ M := by
    exact le_of_sq_le_sq (by rw [sq_abs]; exact h) pm
  unfold deviation at mx
  have a := sq_nonneg (z 0)
  have b := sq_nonneg (z 1)
  have c := sq_nonneg (z 2)
  have d := sq_nonneg (z 7)
  have f := sq_nonneg (Cut.total z)
  refine ⟨le _ ?_,le _ ?_,le _ ?_,le _ ?_,le _ ?_⟩ <;> linarith only [mx,a,b,c,d,f]

theorem band_feed (hk : ∀ i, 0 < k i) (pl : 0 < l) (band : Band k m l B v u)
    (mx : deviation (u-v) = M^2) (pm : 0 ≤ M) :
    |feed k v (u-v)| ≤ k 8*((2+B/k 10)/l*M) := by
  obtain ⟨_,_,_,hh,hu⟩ := dev_bounds _ mx pm
  obtain ⟨py,ps⟩ := band.pos hk pl
  have h10 := hk 10
  have s : shifted v (u-v)-u 6 = (u-v) 7 := by simp [shifted,Cut.total]; ring
  have f := log_bound (M := M) pl (hk 8) py ps band.free band.shift (by simpa only [s] using hh)
  have g := ratio_bound pl (hk 8) py band.free hh
  have q := ratio_bound pl (hk 8) ps band.shift hu
  have r : |ratio k v| ≤ B/k 10 := by
    unfold ratio
    rw [abs_of_pos (div_pos (pl.trans_le band.low) h10)]
    exact div_le_div_of_nonneg_right band.high h10.le
  have b := mul_le_mul r q (abs_nonneg _) (div_nonneg ((pl.trans_le band.low).le.trans band.high) h10.le)
  rw [← abs_mul] at b
  unfold feed marginal
  rw [show v 6+(u-v) 6 = u 6 by simp,show shifted v (u-v)-v 6 = Cut.total (u-v) by simp [shifted] ]
  apply (abs_sub _ _).trans
  apply le_trans (add_le_add (abs_add_le _ _) (le_refl _))
  convert add_le_add (add_le_add f b) g using 1
  ring

#print axioms band_feed

end
end GlobalEnvZ.Crossing.Net.SlowCore
