import NetSlowCoreAbundantOrder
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



def splitCoord (u : Species) := u 0-u 6

theorem drift_graph (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (win : driftWindow k m P)
    (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R v)
    (bd : ∀ z ∈ S, ∀ i, |z i-v i| ≤ M) (hu : u ∈ S) (hw : w ∈ S)
    (pe : 0 < ε) (se : ε ≤ 1)
    (fast : 40*P < ε^2*(k 8*(v 0+v 6))) :
    u 0-w 0 ≤ max 0 (splitCoord u-splitCoord w)+ε*M := by
  by_contra! h
  have da : ε*M < u 0-w 0 := lt_of_le_of_lt (le_add_of_nonneg_left (le_max_left _ _)) h
  have dy : ε*M < u 6-w 6 := by
    unfold splitCoord at h
    linarith only [h,le_max_right (0:ℝ) (u 0-u 6-(w 0-w 6))]
  have gu := (abs_le.mp (drift_product hk hm win hs hp bd hu)).2
  have gw := (abs_le.mp (drift_product hk hm win hs hp bd hw)).1
  unfold prodGap at gu gw
  exact fast.not_ge (joint_increase (hk 8) ((hk 0).trans_le win.2.1) pe se
    (hs.nonneg w hw 0) (hs.nonneg w hw 6) (bd u hu 0) (bd u hu 6) da dy
    (by linarith only [gu,gw]))

#print axioms drift_graph
end
end GlobalEnvZ.Crossing.Net.SlowCore
