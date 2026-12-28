import NetSlowCoreAxisSupplyBalance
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



set_option maxHeartbeats 2400000 in
theorem supply_peak (hk : ∀ i, 0 < k i) (hm : 0 < m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R]) (hu : u ∈ S)
    (rate : m*s = k 10+supplyRate k m)
    (margin : 2*k 1*s*(k 8*v 6)+(k 0+m)*(k 8*E)*max (s-1) 0 <
      (k 0+m)*(k 9+k 10+m)+m*(k 8*v 6))
    (bh : ∀ z ∈ S, |(z-v) 7| ≤ H) (hit : |(u-v) 7| = H)
    (eq : vel k m E R u v 7 = 0) : H = 0 := by
  have bu (z) (hz : z ∈ S) : |Cut.total (z-v)| ≤ s*H := by
    apply le_of_mul_le_mul_left _ hm
    rw [← mul_assoc,rate]
    exact supply_output hk hm.le hs hp tp hz bh
  have x := supply_sensor hk hm.le hs hp hu bu bh (by rw [← mul_assoc,rate])
  have e : (k 9+k 10+m+k 8*v 6+k 8*u 0)*(u-v) 7 =
      k 8*u 0*Cut.total (u-v)+k 8*v 6*((u-v) 0+(u-v) 7) := by
    simp [vel,velocity,envz_field] at eq
    simp [Cut.total]
    linarith only [eq]
  have n := hs.nonneg u hu
  have t : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (hs.totals u hu) 0
  have q : u 0 ≤ E := by linarith only [t,n 1,n 2,n 3,n 5,n 7]
  have p := mul_nonneg (hk 8).le (n 0)
  have r := mul_pos (hk 8) (hp.1 6)
  have l := add_pos (add_pos (add_pos (hk 9) (hk 10)) hm) r
  have b := (congrArg abs e).le.trans (abs_add_le _ _)
  rw [abs_mul,abs_of_pos (add_pos_of_pos_of_nonneg l p),hit,abs_mul,abs_of_nonneg p,
    abs_mul (k 8*v 6),abs_of_pos r] at b
  by_contra ne
  have hn := lt_of_le_of_ne (hit ▸ abs_nonneg ((u-v) 7) : 0 ≤ H) (Ne.symm ne)
  have cost := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (le_max_left (s-1) 0) p).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q (hk 8).le) (le_max_right _ 0))) hn.le
  have a := add_pos (hk 0) hm
  linarith only [mul_le_mul_of_nonneg_left b a.le,mul_le_mul_of_nonneg_left x r.le,
    mul_le_mul_of_nonneg_left (bu u hu) (mul_nonneg a.le p),
    mul_le_mul_of_nonneg_left cost a.le,mul_lt_mul_of_pos_right margin hn]

#print axioms supply_peak

end
end GlobalEnvZ.Crossing.Net.SlowCore
