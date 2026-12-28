import NetSlowCoreShiftWork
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



variable {X V O : ℝ}

theorem mix_bound (e0 : 0 ≤ e) (p : 0 ≤ V) (b : V ≤ e*T) (U X : ℝ) :
    |V*X*U| ≤ e*(U^2/4+T^2*X^2) := by
  rw [abs_mul,abs_mul,abs_of_nonneg p]
  have f := mul_le_mul_of_nonneg_right b (mul_nonneg (abs_nonneg X) (abs_nonneg U))
  have g := mul_nonneg e0 (sq_nonneg (|U|/2-T*|X|))
  rw [sub_sq,mul_pow,div_pow,sq_abs,sq_abs] at g
  linarith only [g,f]

set_option maxHeartbeats 1500000 in
theorem regular_loss_bound (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (ep : 0 < e) (pe : 0 ≤ ε) (eq : ε*(k 8*v 0) = e)
    (nv : 0 ≤ v 0) (ny : 0 ≤ u 6)
    (y : k 8*u 6 ≤ T*(k 8*v 0))
    (a : k 8*v 0+k 9+k 10+2*m ≤ T*(k 8*v 0))
    (c0 : e*(1+T+T^2) ≤ 1/2) (c1 : e ≤ k 1/k 0)
    (c2 : e ≤ k 1/k 0*(k 3/k 2))
    (c3 : e*(1+T+T^2) ≤ (k 9+k 10)/B/k 8) :
    e/2*deviation (u-v) ≤ regularCorrected k m B ε v u := by
  let z := u-v
  have h0 := hk 0
  have h2 := hk 2
  have h4 := hk 4
  have h8 := hk 8
  have h9 := hk 9
  have h10 := hk 10
  have tp : 0 ≤ T := by
    by_contra! bad
    linarith only [a,mul_nonpos_of_nonpos_of_nonneg bad.le (mul_nonneg h8.le nv),
      mul_nonneg h8.le nv,h9,h10,hm]
  have cost : ε*(k 8*v 0+k 9+k 10+2*m) ≤ e*T := by
    rw [← eq]
    linarith only [mul_le_mul_of_nonneg_left a pe]
  have input : ε*(k 8*u 6) ≤ e*T := by
    rw [← eq]
    linarith only [mul_le_mul_of_nonneg_left y pe]
  have c := mix_bound ep.le (by positivity) cost (Cut.total z) (z 7)
  have f := mix_bound ep.le (by positivity) input (Cut.total z) (z 0)
  have o : ε*k 10 ≤ e*T := by
    linarith only [cost,mul_nonneg pe (mul_nonneg h8.le nv),mul_nonneg pe h9.le,mul_nonneg pe hm]
  have loss : regularLoss k B z = (z 0)^2/2 + k 1/k 0*(z 1)^2 +
      k 1/k 0*(k 3/k 2)*(z 2)^2 + (k 9+k 10)/B/k 8*(z 7)^2 := by
    unfold regularLoss loss3 weight3
    have r : (k 9+k 10)/B*(z 7)^2/k 8 = (k 9+k 10)/B/k 8*(z 7)^2 := by ring
    rw [r]
    field_simp
    ring
  unfold regularCorrected
  change e/2*deviation z ≤ regularLoss k B z+ε*(-k 10*(z 7)^2+k 8*v 0*(Cut.total z)^2+
    k 8*u 6*z 0*Cut.total z-(k 8*v 0+k 9+k 10+2*m)*Cut.total z*z 7)
  unfold deviation
  linarith only [loss,(abs_le.mp c).2,(abs_le.mp f).1,
    congrArg (fun q => q*(Cut.total z)^2) eq,
    mul_le_mul_of_nonneg_right c0 (sq_nonneg (z 0)),
    mul_le_mul_of_nonneg_right c1 (sq_nonneg (z 1)),
    mul_le_mul_of_nonneg_right c2 (sq_nonneg (z 2)),
    mul_le_mul_of_nonneg_right c3 (sq_nonneg (z 7)),
    mul_le_mul_of_nonneg_right o (sq_nonneg (z 7)),
    mul_nonneg (mul_nonneg ep.le tp) (sq_nonneg (z 0)),
    mul_nonneg ep.le (sq_nonneg (z 0)),mul_nonneg ep.le (sq_nonneg (z 1)),
    mul_nonneg ep.le (sq_nonneg (z 2)),mul_nonneg ep.le (sq_nonneg (z 7))]

#print axioms regular_loss_bound

end
end GlobalEnvZ.Crossing.Net.SlowCore
