import NetSlowCoreAbundantFast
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



theorem fast_steady (hk : ∀ i, 0 < k i) (hr : 0 < R) (hm : 0 ≤ m)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (err : |captureError R v| ≤ ε*E) :
    v 3+v 5 ≤ (transferLag k R*k 4+ε)*E := by
  have a : netTransfer k v = k 4*v 2-m*v 3 := by
    have h := hp.2 3
    simp [envz_field] at h
    unfold netTransfer
    linarith only [h]
  have b : netTransfer k v = (k 7+m)*v 5 := by
    have h := hp.2 5
    simp [envz_field] at h
    unfold netTransfer
    linarith only [h]
  have n := hp.1
  have e : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun tp 0
  have t : v 2 ≤ E := by linarith only [e,n 0,n 1,n 3,n 5,n 7]
  have lo : 0 < netTransfer k v := b.symm ▸ mul_pos (add_pos_of_pos_of_nonneg (hk 7) hm) (n 5)
  have hi : netTransfer k v ≤ k 4*E := by
    linarith only [a,mul_nonneg hm (n 3).le,mul_le_mul_of_nonneg_left t (hk 4).le]
  have d : k 7*|v 5| ≤ k 4*E := by
    rw [abs_of_pos (n 5)]
    linarith only [b,hi,mul_nonneg hm (n 5).le]
  have z : netTransfer k 0 = 0 := by simp [netTransfer]
  have f := fast_donor (v := 0) (u := v) (G := k 4*E) hk hr
    (by rw [z,sub_zero,abs_of_pos lo]; exact hi) (by rw [sub_zero]; exact d)
  have c : captureError R 0 = 0 := by simp [captureError]
  rw [sub_zero,c,sub_zero,abs_of_pos (n 3),abs_of_pos (n 5)] at f
  linarith only [f,err]

#print axioms fast_steady
end
end GlobalEnvZ.Crossing.Net.SlowCore
