import NetSlowCoreThinReserveScale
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


theorem thin_mag (hs : Core k m E R S) (hv : v ∈ S)
    (cap : ∀ z ∈ S, mobile z ≤ Growth.Y k)
    (y : ∀ z ∈ S, z 6 ≤ 2*Growth.Y k) (hu : u ∈ S) :
    mag5 (u-v) ≤ 6*Growth.Y k := by
  have h (i : Fin 8) : |(u-v) i| ≤ u i+v i := by
    rw [Pi.sub_apply]
    simpa [abs_of_nonneg (hs.nonneg u hu i),abs_of_nonneg (hs.nonneg v hv i)] using
      abs_sub (u i) (v i)
  have a := cap u hu
  have b := cap v hv
  unfold mobile at a b
  unfold mag5 size
  linarith only [a,b,h 0,h 1,h 2,h 7,h 6,y u hu,y v hv]

def adpCost (P : ℝ) := reserveCost P+24*offsetCost P

set_option maxHeartbeats 1500000 in
theorem thin_adp (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (w : ExchangeWindow k P) (o : k 10 ≤ P)
    (hs : Core k m E R S) (hv : v ∈ S)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (cap : ∀ z ∈ S, mobile z ≤ Growth.Y k)
    (y : ∀ z ∈ S, z 6 ≤ 2*Growth.Y k) (hu : u ∈ S) :
    u 0 ≤ adpCost P*(speed k E R+driftWeight k m v)*Growth.Y k := by
  have p := zero_lt_one.trans_le w.unit
  have py := Growth.Y_pos hk
  have pe := speed_pos hk he hr
  have pw : 0 < driftWeight k m v :=
    add_pos_of_nonneg_of_pos hm (mul_pos (Critical.coeff hk).2.2.2 (hp.1 0))
  have pr : 0 < reserveCost P := by unfold reserveCost; positivity
  have pc : 0 < offsetCost P := by unfold offsetCost spanCost carry; positivity
  have b (z) (hz : z ∈ S) := thin_mag hs hv cap y hz
  have fl (z) (hz : z ∈ S) := c_peak hk hm hs hp tp b hz
  have h (z) (hz : z ∈ S) : |(z-v) 7| ≤ 6*Growth.Y k := (mag_rows _ (b z hz)).2.2.2.1
  obtain ⟨s,eq,err⟩ := offset_flux hk hm hp
  have r := offset_bound hk hm hs hp hu w (by positivity : 0 ≤ speed k E R*(6*Growth.Y k))
    (by positivity : 0 ≤ driftWeight k m v*(6*Growth.Y k)+speed k E R*(6*Growth.Y k)) fl eq
    (fun z hz => err z _ _ (fl z hz) (h z hz)) y u hu
  unfold adpCost
  linarith only [(abs_le.mp r).2,reserve_scale hk hm w o hp,
    mul_pos (mul_pos pr pe) py,mul_pos (mul_pos pc pw) py]

#print axioms thin_mag
#print axioms thin_adp
end
end GlobalEnvZ.Crossing.Net.SlowCore
