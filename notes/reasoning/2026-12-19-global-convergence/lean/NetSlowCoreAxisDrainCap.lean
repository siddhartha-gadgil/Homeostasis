import NetSlowCoreAxisDrainFlux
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



def drainFactor (k : Nine.Rates) := drainCost k*(drainCost k+9)

set_option maxHeartbeats 2000000 in
theorem drain_cap (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hd : Drain k d) (hs : Core k m E R S) (hu : u ∈ S) (low : 16*R ≤ Growth.Y k)
    (e : d*H = m*(E+2*R)) : u 0 ≤ drainFactor k*H := by
  have p := drain_cost hk
  have pc := zero_lt_one.trans_le p
  have dp := hd.pos
  have hn : 0 ≤ H := nonneg_of_mul_nonneg_right (show 0 ≤ d*H by rw [e]; positivity) dp
  have high : (drainCost k+8)*H ≤ drainFactor k*H := by
    apply mul_le_mul_of_nonneg_right _ hn
    unfold drainFactor
    linarith only [p,mul_le_mul_of_nonneg_right p pc.le]
  have n := hs.nonneg u hu
  rcases le_total E (2*H) with sm|large
  · apply le_trans _ high
    have t : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (hs.totals u hu) 0
    linarith only [t,n 1,n 2,n 3,n 5,n 7,sm,hn,mul_nonneg pc.le hn]
  have peak (z) (hz : z ∈ S) := drain_peak hk hm hd hs hz low e large
  rcases le_total d (drainBind k*E) with strong|weak
  · obtain ⟨r,nr,b,a⟩ := peak u hu
    have r4 : r ≤ 4*H := by
      apply le_of_mul_le_mul_left _ dp
      linarith only [b,mul_le_mul_of_nonneg_right strong nr]
    apply le_trans _ high
    linarith only [a,r4,n 4]
  have bd (z) (hz : z ∈ S) : drainBind k*E*z 4 ≤ (drainCost k+8)*(d*H) := by
    obtain ⟨r,_,b,a⟩ := peak z hz
    have pn := mul_pos (drain_bind_pos hk) he
    have x : z 4 ≤ drainCost k*H+2*r := by
      linarith only [a,hs.nonneg z hz 0,hs.nonneg z hz 4]
    linarith only [b,mul_le_mul_of_nonneg_left x pn.le,
      mul_le_mul_of_nonneg_right weak (mul_nonneg pc.le hn)]
  have f := drain_sensor hk hm hd hs hu low bd
  apply le_of_mul_le_mul_left _ dp
  have h : m*E ≤ d*H := by linarith only [e,mul_nonneg hm hr.le]
  unfold drainFactor
  linarith only [f,mul_le_mul_of_nonneg_left h pc.le]

#print axioms drain_cap

end
end GlobalEnvZ.Crossing.Net.SlowCore
