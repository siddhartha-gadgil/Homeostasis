import NetSlowCoreAdjustLoad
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


def loadCost (b g d f c : ℝ) := 2*(b+g+d+f)*(b+g+f)/(c*b)

set_option maxHeartbeats 1200000 in
theorem adjustable_supply (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (hm : 0 ≤ m) (hs : Core k m E R S) (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (hp : Growth.PositiveSteady k m E R v) (hv : v ∈ S)
    (hu : u ∈ S) (mx : ∀ z ∈ S, mobile z ≤ Q) (att : mobile u = Q)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f)
    (hd : k 0*d=1) (hg : k 2*g=1+k 1*d) (hb : k 4*b=1+k 3*g)
    (pc : 0 < c) (lc : c ≤ 1) (cf : c ≤ k 10*f)
    (cap : Growth.Y k + Cut.factor k*Q ≤ L*Q) (small : 2*f*L ≤ b) :
    Q ≤ loadCost b g d f c*(inflow k m E v+speed k E R*((1+L)*Q)) := by
  have hv' : v ∈ pool E R := ⟨hs.nonneg v hv,hs.totals v hv⟩
  have mn : 0 ≤ Q := by
    rw [← att]
    have n := hs.nonneg u hu
    unfold mobile
    linarith only [n 0,n 1,n 2,n 7]
  have out (z) (hz : z ∈ S) : z 6 ≤ L*Q := by
    apply (active hk he hm hs hw z hz).trans
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mx z hz)
      (Cut.factor_pos hk).le)).trans cap
  have sv : stock v ≤ (1+L)*Q := by
    unfold stock
    linarith only [mx v hv,out v hv]
  have fl (z) (hz : z ∈ S) : k 7*z 5 ≤ k 7*v 5+speed k E R*((1+L)*Q) :=
    (flux_peak hk hm he hr le_rfl hv' (funext hp.2) hs hz).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left sv (speed_pos hk he hr).le))
  have l := adjustable_load hm he hs hu pb pg pd pf hd hg hb pc lc cf fl out
  rw [att] at l
  unfold loadCost inflow
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos pc pb)]
  linarith only [l,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right small mn) pc.le]

#print axioms adjustable_supply

end
end GlobalEnvZ.Crossing.Net.SlowCore
