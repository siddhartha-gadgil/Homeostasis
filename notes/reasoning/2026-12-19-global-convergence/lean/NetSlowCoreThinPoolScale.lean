import NetSlowCoreThinMobileScale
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


def thinPoolCost (P : ℝ) :=
  equilibriumCost P*reserveCost P+6*((2*P^4+1)*spanCost P+adpCost P*P^4)

set_option maxHeartbeats 2200000 in
theorem thin_pool_scale (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (w : ExchangeWindow k P) (o : k 10 ≤ P) (sm : m ≤ 1)
    (hs : Core k m E R S) (hv : v ∈ S)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (cap : ∀ z ∈ S, mobile z ≤ Growth.Y k)
    (y : ∀ z ∈ S, z 6 ≤ 2*Growth.Y k) (hu : u ∈ S) :
    mobile u ≤ thinPoolCost P*(speed k E R+driftWeight k m v)*Growth.Y k := by
  have p := zero_lt_one.trans_le w.unit
  have py := Growth.Y_pos hk
  have pe := speed_pos hk he hr
  have pw : 0 < driftWeight k m v :=
    add_pos_of_nonneg_of_pos hm (mul_pos (Critical.coeff hk).2.2.2 (hp.1 0))
  have pr : 0 < reserveCost P := by unfold reserveCost; positivity
  have pc : 0 < adpCost P := by unfold adpCost offsetCost spanCost carry; positivity
  have ps : 0 < spanCost P := by unfold spanCost carry; positivity
  have pq : 0 < equilibriumCost P := by unfold equilibriumCost; positivity
  have h8 := hk 8
  have pn := add_pos (hk 9) (hk 10)
  let L := (speed k E R+driftWeight k m v)*(6*Growth.Y k)
  have pl : 0 < L := by unfold L; positivity
  have b (z) (hz : z ∈ S) := thin_mag hs hv cap y hz
  have fl (z) (hz : z ∈ S) : k 7*|(z-v) 5| ≤ L := by
    apply (c_peak hk hm hs hp tp b hz).trans
    unfold L
    linarith only [mul_pos pw py]
  have out (z) (hz : z ∈ S) :
      k 8*z 0*|(z-v) 6| ≤ (k 9+k 10)*adpCost P*P^4*L := by
    have r : k 8*z 0 ≤ adpCost P*(speed k E R+driftWeight k m v)*P^4*(k 9+k 10) := by
      linarith only [mul_le_mul_of_nonneg_left (thin_adp hk hm he hr w o hs hv hp tp cap y hz) h8.le,
        mul_le_mul_of_nonneg_left (setpoint_upper hk w) (mul_pos pc (add_pos pe pw)).le]
    unfold L
    linarith only [mul_le_mul r (mag_rows _ (b z hz)).2.2.2.2 (abs_nonneg _) (by positivity)]
  obtain ⟨q,_,l,h,a,c,f⟩ := cumulative_peaks hk hm hs hp hu fl out
  obtain ⟨x,_,z⟩ := cumulative_delay hk w q a c f pl.le
  have low : k 8*v 6 ≤ 2*P^4*(k 9+k 10) := by
    linarith only [setpoint_upper hk w,mul_le_mul_of_nonneg_left (y v hv) h8.le]
  have bound : q 0 ≤ 2*P^4*spanCost P*L+adpCost P*P^4*L := by
    apply le_of_mul_le_mul_left _ pn
    linarith only [h,mul_le_mul_of_nonneg_left x (mul_pos h8 (hp.1 6)).le,
      mul_le_mul_of_nonneg_right low (mul_pos ps pl).le]
  have diff : mobile u-mobile v ≤ q 3 := by
    have g := (abs_le.mp (l u hu 3)).2
    simp [six,mobile] at g
    unfold mobile
    linarith only [g]
  have eq := equilibrium_mobile hk hm sm w hp (y v hv)
  unfold thinPoolCost
  unfold L at bound z
  linarith only [diff,z,bound,eq,mul_le_mul_of_nonneg_left (reserve_scale hk hm w o hp) pq.le,
    mul_pos (mul_pos (mul_pos pq pr) pe) py]

#print axioms thin_pool_scale
end
end GlobalEnvZ.Crossing.Net.SlowCore
