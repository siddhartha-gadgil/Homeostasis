import NetSlowCoreThinOffsetFlux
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


def driftCost (P : ℝ) := 16*P^5*offsetCost P

theorem driftCost_pos (pp : 1 ≤ P) : 0 < driftCost P := by
  have p := zero_lt_one.trans_le pp
  unfold driftCost offsetCost spanCost carry
  positivity

set_option maxHeartbeats 2200000 in
theorem offset_scale (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (w : ExchangeWindow k P) (o : k 10 ≤ P) (low : k 8*v 6 ≤ P^4*(k 9+k 10))
    (hu : u ∈ S) (bd : ∀ z ∈ S, mag5 (z-v) ≤ mag5 (u-v))
    (pos : 0 < mag5 (u-v))
    (pd : 0 < d) (slow : speed k E R ≤ d)
    (cap : ∀ z ∈ S, mobile z ≤ d*Growth.Y k)
    (small : Cut.factor k*d ≤ 1)
    (tiny : 2*(9+2*Cut.factor k)*swingCost P*d < 1)

    (absorb : driftCost P*swingCost P*d ≤ 1) :
    driftWeight k m v < driftCost P*speed k E R := by
  have py := Growth.Y_pos hk
  have pw : 0 < driftWeight k m v :=
    add_pos_of_nonneg_of_pos hm (mul_pos (Critical.coeff hk).2.2.2 (hp.1 0))
  have pc := speed_pos hk he hr
  have ps := swing_pos w.unit
  let M := mag5 (u-v)
  let L := speed k E R*M
  let H := swingCost P*(d*M)
  have pl : 0 < L := mul_pos pc pos
  have ph : 0 < H := mul_pos ps (mul_pos pd pos)
  obtain ⟨z,hz,_,big⟩ := adp_necessary hk he hm hs hw hp tp w low hu bd pos pd slow cap small tiny
  obtain ⟨s,eq,err⟩ := offset_flux hk hm hp
  have fl (i) (hi : i ∈ S) : k 7*|(i-v) 5| ≤ L := c_peak hk hm hs hp tp bd hi
  have h (i) (hi : i ∈ S) : |(i-v) 7| ≤ H :=
    thin_swing hk w hs hm hp tp low bd hu pd slow cap i hi 0 (by decide)
  have y (i) (hi : i ∈ S) : i 6 ≤ 2*Growth.Y k := by
    linarith only [active hk he hm hs hw i hi,
      mul_le_mul_of_nonneg_left (cap i hi) (Cut.factor_pos hk).le,
      mul_le_mul_of_nonneg_right small py.le]
  have b := offset_bound hk hm hs hp hu w pl.le (add_pos (mul_pos pw ph) pl).le fl eq
    (fun i hi => err i L H (fl i hi) (h i hi)) y z hz
  have r : driftWeight k m v*M < 4*P^5*offsetCost P*(L+(driftWeight k m v*H+L)) := by
    have pp := zero_lt_one.trans_le w.unit
    linarith only [big,mul_le_mul_of_nonneg_right (drift_ceiling hk w o) (abs_nonneg (z 0-v 0)),
      mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ P^5)]
  apply lt_of_mul_lt_mul_right _ pos.le
  have t := mul_le_mul_of_nonneg_right absorb (mul_pos pw pos).le
  unfold driftCost at t ⊢
  dsimp [L,H,M] at r
  linarith only [t,r,mul_pos pw pos]

#print axioms offset_scale
end
end GlobalEnvZ.Crossing.Net.SlowCore
