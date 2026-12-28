import NetSlowCoreAxisTaperSlow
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


open Critical.Copy Critical.Copy.Passage
variable {δ : ℝ}

theorem time_small (pw : 0 < W) (pu : 0 < U) :
    ∃ e > 0, ∀ {k : Nine.Rates} {T ε : ℝ} {F G : ℝ → Copy.Rows},
    (∀ i, 0 < k i) → ExchangeWindow k W → k 10 ≤ W → 2/k 7 ≤ U →
    TimeRows k T ε F G → 4/T+ε ≤ e → ∀ i, F 0 i ≤ e → F 0 1 < 1/4 := by
  have pp : 0 < logCeil W := pw.trans_le (le_max_left _ _)
  have pc := log_floor_pos pw zero_lt_one
  obtain ⟨e,pe,h⟩ := log_unrestricted pw zero_lt_one pu (by norm_num : (0:ℝ)<2)
    (by positivity : 0 < logFloor W 1/(48*logCeil W))
  refine ⟨min e 1,lt_min pe zero_lt_one,?_⟩
  intro k T ε F G hk w o j r le i sm
  have pt := r.pos
  have n := r.error
  have b := r.box
  have hx : timePoint 0 ∈ timeSet T := ⟨0,⟨by linarith,pt.le⟩,rfl⟩
  have eh : 0 < 4/T+ε := by positivity
  have bh z (hz : z ∈ timeSet T) : onTime (taperRows T F) z 4 ≤ 2*1 := by
    simpa only [mul_one] using (b.bound z hz 4).2
  have eq : onTime (taperRows T F) (timePoint 0) = F 0 := by
    funext j
    simp [onTime,timePoint,taperRows,taper]
  have a := h hk w o le_rfl b bh eh (le.trans (min_le_left _ _)) j r.last _ hx i
    (by rw [eq]; simpa [Center.weight] using sm.trans (min_le_left _ _))
  obtain ⟨s,_⟩ := log_window hk w o zero_lt_one le_rfl le_rfl
  have u := (s.mean eh (le.trans (min_le_right _ _)) (b.bound _ hx) (bh _ hx)).2.2 2
  rw [eq] at u a
  norm_num [logRead] at u
  rw [lt_div_iff₀ (by positivity)] at a
  apply lt_of_mul_lt_mul_left _ pc.le
  linarith only [u,a,mul_pos pc eh]

#print axioms time_small
end
end GlobalEnvZ.Crossing.Net.SlowCore
