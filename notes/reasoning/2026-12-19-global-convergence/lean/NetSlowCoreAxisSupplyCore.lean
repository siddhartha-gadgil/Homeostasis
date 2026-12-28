import NetSlowCoreAxisSupplyPeak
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



set_option maxHeartbeats 2000000 in
theorem supply_core (hk : ∀ i, 0 < k i) (hm : 0 < m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R]) (hu : u ∈ S)
    (rate : m*s = k 10+supplyRate k m)
    (margin : 2*k 1*s*(k 8*v 6)+(k 0+m)*(k 8*E)*max (s-1) 0 <
      (k 0+m)*(k 9+k 10+m)+m*(k 8*v 6)) : u = v := by
  obtain ⟨z,hz,e,bd⟩ := six_coordinate hs hp hu 0
  have bh (i) (hi : i ∈ S) : |(i-v) 7| ≤ |(z-v) 7| := bd i hi
  have zero := supply_peak hk hm hs hp tp hz rate margin bh rfl e
  rw [zero] at bh
  have bu (i) (hi : i ∈ S) : |Cut.total (i-v)| ≤ 0 := by
    apply le_of_mul_le_mul_left _ hm
    simpa only [mul_zero] using supply_output hk hm.le hs hp tp hi bh
  have bx (i) (hi : i ∈ S) : |mobile (i-v)| ≤ 0 := by
    have t := supply_gain hk hm.le hs hp hi bu bh (by simp)
    rw [abs_nonpos_iff.mp (bu i hi),zero_sub,abs_neg] at t
    exact t
  have ct := (pool_transfer hk hm.le hs hp tp bx bu hu).1
  have ht := sensor_peak hk hm.le hs hp bx bu hu
  have t : |(u-v) 2| ≤ 0 := by
    apply le_of_mul_le_mul_left _ (add_pos (add_pos (hk 3) (hk 4)) hm)
    simpa only [mul_zero] using ht
  have a := sensor_mid hk hm.le hs hp bx bu (T := 0) (fun i hi => by
    apply le_of_mul_le_mul_left _ (add_pos (add_pos (hk 3) (hk 4)) hm)
    simpa only [mul_zero] using sensor_peak hk hm.le hs hp bx bu hi) hu
  have x := bx u hu
  have y := bu u hu
  have h := bh u hu
  simp only [add_zero,abs_nonpos_iff,mobile,Cut.total] at a x y h t ct
  obtain ⟨h3,h4⟩ := pools (hs.totals u hu) tp
  have az := vanish (v := fun i => |(u-v) i|) (fun _ => abs_nonneg _) h3 h4
    (by
      have z0 : (u-v) 0 = 0 := by linarith only [a,h]
      have z1 : (u-v) 1 = 0 := by linarith only [x,a,h,t]
      have z6 : (u-v) 6 = 0 := by linarith only [y,h]
      simp only [AllCapture.total,z0,z1,t,ct,z6,h,abs_zero,add_zero,le_refl])
  ext i
  exact sub_eq_zero.mp (abs_eq_zero.mp (congrFun az i))

#print axioms supply_core

end
end GlobalEnvZ.Crossing.Net.SlowCore
