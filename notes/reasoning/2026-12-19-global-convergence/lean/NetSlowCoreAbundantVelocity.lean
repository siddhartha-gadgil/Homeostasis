import NetSlowCoreAbundantProduct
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
theorem drift_velocity (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (win : driftWindow k m P)
    (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R v)
    (bd : ∀ z ∈ S, ∀ i, |z i-v i| ≤ M) (hu : u ∈ S) :
    ∀ i, |velocity k m E R u i| ≤ 10*(P*M) := by
  have f := drift_flux hk hm win hs hp bd hu
  have j := abs_le.mp f.2
  have l := abs_le.mp f.1
  have g := abs_le.mp (drift_product hk hm win hs hp bd hu)
  unfold netTransfer at l
  unfold prodGap at g
  obtain ⟨dm,d0,d1,d2,d3,d4,d9,d10⟩ := win
  have n := mul_nonneg (hm.trans dm) ((abs_nonneg _).trans (bd u hu 0))
  intro i
  fin_cases i
  · have h := hp.2 0
    simp [velocity,envz_field,abs_le] at h ⊢
    constructor <;> linarith only [h,n,drift_term (hk 0).le d0 (bd u hu 0),
      drift_term (hk 1).le d1 (bd u hu 1),
      drift_term (hk 9).le d9 (bd u hu 7),
      drift_term (hk 10).le d10 (bd u hu 7),
      drift_term hm dm (bd u hu 0),
      g]
  · have h := hp.2 1
    simp [velocity,envz_field,abs_le] at h ⊢
    constructor <;> linarith only [h,n,drift_term (hk 0).le d0 (bd u hu 0),
      drift_term (hk 1).le d1 (bd u hu 1),
      drift_term (hk 2).le d2 (bd u hu 1),
      drift_term (hk 3).le d3 (bd u hu 2),
      drift_term hm dm (bd u hu 1),
      j]
  · have h := hp.2 2
    simp [velocity,envz_field,abs_le] at h ⊢
    constructor <;> linarith only [h,n,drift_term (hk 2).le d2 (bd u hu 1),
      drift_term (hk 3).le d3 (bd u hu 2),
      drift_term (hk 4).le d4 (bd u hu 2),
      drift_term hm dm (bd u hu 2)]
  · have h := hp.2 3
    simp [velocity,envz_field,abs_le] at h ⊢
    constructor <;> linarith only [h,n,drift_term (hk 4).le d4 (bd u hu 2),
      l,
      drift_term hm dm (bd u hu 3)]
  · have h := hp.2 4
    simp [velocity,envz_field,abs_le] at h ⊢
    constructor <;> linarith only [h,n,drift_term (hk 10).le d10 (bd u hu 7),
      l,
      drift_term hm dm (bd u hu 4)]
  · have h := hp.2 5
    simp [velocity,envz_field,abs_le] at h ⊢
    constructor <;> linarith only [h,n,l,
      j,
      drift_term hm dm (bd u hu 5)]
  · have h := hp.2 6
    simp [velocity,envz_field,abs_le] at h ⊢
    constructor <;> linarith only [h,n,j,
      drift_term (hk 9).le d9 (bd u hu 7),
      drift_term hm dm (bd u hu 6),
      g]
  · have h := hp.2 7
    simp [velocity,envz_field,abs_le] at h ⊢
    constructor <;> linarith only [h,n,g,
      drift_term (hk 9).le d9 (bd u hu 7),
      drift_term (hk 10).le d10 (bd u hu 7),
      drift_term hm dm (bd u hu 7)]

#print axioms drift_velocity
end
end GlobalEnvZ.Crossing.Net.SlowCore
