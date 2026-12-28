import NetSlowCoreAbundantBound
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



set_option maxHeartbeats 1200000 in
theorem drift_product (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (win : driftWindow k m P)
    (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R v)
    (bd : ∀ z ∈ S, ∀ i, |z i-v i| ≤ M) (hu : u ∈ S) :
    |prodGap k u v| ≤ 5*(P*M) := by
  apply product_peak hs hu
  intro z hz
  have j := abs_le.mp (drift_flux hk hm win hs hp bd hz).2
  obtain ⟨dm,d0,d1,_,_,_,d9,d10⟩ := win
  have n := mul_nonneg (hm.trans dm) ((abs_nonneg _).trans (bd z hz 0))
  constructor
  · have h := hp.2 0
    simp [velocity,envz_field,prodGap,abs_le] at h ⊢
    constructor <;> linarith only [h,n,drift_term (hk 0).le d0 (bd z hz 0),
      drift_term (hk 1).le d1 (bd z hz 1),
      drift_term (hk 9).le d9 (bd z hz 7),
      drift_term (hk 10).le d10 (bd z hz 7),
      drift_term hm dm (bd z hz 0)]
  · have h := hp.2 6
    simp [velocity,envz_field,prodGap,abs_le] at h ⊢
    constructor <;> linarith only [h,n,j,
      drift_term (hk 9).le d9 (bd z hz 7),
      drift_term hm dm (bd z hz 6)]

#print axioms drift_product
end
end GlobalEnvZ.Crossing.Net.SlowCore
