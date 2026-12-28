import NetSlowCoreAbundantSteady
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



variable {δ : ℝ}

theorem reserve_steady (hk : ∀ i, 0 < k i) (hr : 0 < R) (hm : 0 ≤ m)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (res : δ*R ≤ v 4) (ld : δ ≤ 1) :
    δ*(v 3+v 5) ≤ transferLag k R*k 4*E := by
  have n := hp.1
  have r : v 4+v 5+v 6+v 7 = R := congrFun tp 1
  have e : |captureError R v| ≤ (1-δ)*v 3 := by
    unfold captureError
    rw [abs_mul,abs_of_pos (n 3),abs_of_nonpos
      (sub_nonpos.mpr ((div_le_one hr).mpr (by linarith only [r,n 5,n 6,n 7])))]
    apply mul_le_mul_of_nonneg_right _ (n 3).le
    linarith only [(le_div_iff₀ hr).mpr res]
  have he : 0 < E := by
    have t : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun tp 0
    linarith only [t,n 0,n 1,n 2,n 3,n 5,n 7]
  have q := fast_steady (ε := |captureError R v|/E) hk hr hm hp tp
    (by rw [div_mul_cancel₀ _ he.ne'])
  rw [add_mul,div_mul_cancel₀ _ he.ne'] at q
  linarith only [e,q,mul_le_mul_of_nonneg_right ld (n 5).le]

theorem reserve_error (hr : 0 < R) (hu : envzCons u = ![E,R]) (n : ∀ i, 0 ≤ u i)
    (res : δ*R ≤ u 4) (pv : 0 ≤ v 3) :
    |captureError R u-captureError R v| ≤
      (1-δ)*|(u-v) 3|+v 3/R*|(u-v) 4| := by
  have r : u 4+u 5+u 6+u 7 = R := congrFun hu 1
  rw [show captureError R u-captureError R v =
    (u 4/R-1)*(u 3-v 3)+(u 4-v 4)/R*v 3 by unfold captureError; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_div,abs_of_pos hr,abs_of_nonneg pv,abs_of_nonpos
    (sub_nonpos.mpr ((div_le_one hr).mpr (by linarith only [r,n 5,n 6,n 7])))]
  simp only [Pi.sub_apply]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    linarith only [(le_div_iff₀ hr).mpr res]
  exact le_of_eq (by ring)

#print axioms reserve_steady
#print axioms reserve_error
end
end GlobalEnvZ.Crossing.Net.SlowCore
