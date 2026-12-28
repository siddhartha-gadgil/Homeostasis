import NetSlowCoreAxisLogRatio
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


open Critical.Copy Critical.Copy.Center
variable {θ : ℝ}

def logFloor (W l : ℝ) :=
  min l (min (1/W) (min (l*(logBase W*(1/W)/W))
    (min (logBase W*(logBase W/W)) (min (l*(logBase W*(1/W))) (1/W*(logBase W/W))))))

def logCeil (W : ℝ) := max W (max (W*W) (W*W*W))

theorem log_floor_pos (pw : 0 < W) (pl : 0 < l) : 0 < logFloor W l := by
  unfold logFloor logBase
  positivity

set_option maxHeartbeats 2200000 in
theorem log_window (hk : ∀ i, 0 < k i) (w : ExchangeWindow k W) (o : k 10 ≤ W)
    (pl : 0 < l) (low : l ≤ θ) (hi : θ ≤ 1) :
    LogScale k θ (logFloor W l) (logCeil W) (k 1*Sensor.ratio k/k 10)
      (k 1/k 0) (k 2*Critical.τ k/(k 3+k 4)) ∧ logBase W*(1/W) ≤ k 1*Sensor.ratio k := by
  have pw := zero_lt_one.trans_le w.unit
  have pb : 0 < logBase W := by unfold logBase; positivity
  have po := hk 10
  obtain ⟨r,u,t,v,e⟩ := log_ratio hk w
  have lb : logBase W*(1/W) ≤ k 1*Sensor.ratio k := by
    rw [e]
    exact mul_le_mul r ((div_le_iff₀ pw).mpr (by linarith only [w.fi]))
      (by positivity) (pb.le.trans r)
  have ub : k 1*Sensor.ratio k ≤ W*W := e.le.trans (mul_le_mul u w.f (hk 4).le pw.le)
  have pos := mul_pos (hk 1) (Critical.coeff hk).1
  have mn : logFloor W l ≤ logFloor W l := le_rfl
  simp only [logFloor,le_min_iff] at mn
  obtain ⟨a,b,c,d,f,g⟩ := mn
  have mx : logCeil W ≤ logCeil W := le_rfl
  simp only [logCeil,max_le_iff] at mx
  obtain ⟨i,j,n⟩ := mx
  have pt := pl.trans_le low
  have y := add_pos (hk 3) (hk 4)
  refine ⟨⟨log_floor_pos pw pl,w.unit.trans i,a.trans low,hi,a.trans (low.trans hi),
    c.trans ?_,b.trans ?_,d.trans ?_,?_,?_,?_,ub.trans j,f.trans ?_,b.trans ?_,
    g.trans ?_,log_balance hk,div_mul_cancel₀ _ (hk 0).ne',div_mul_cancel₀ _ y.ne'⟩,lb⟩
  · exact mul_le_mul low ((div_le_div_of_nonneg_right lb pw.le).trans (div_le_div_of_nonneg_left pos.le po o)) (by positivity) pt.le
  · rw [div_le_div_iff₀ pw (hk 0)]
    linarith only [w.ab]
  · rw [mul_div_right_comm]
    exact mul_le_mul r t (by positivity) (pb.le.trans r)
  · apply le_trans _ n
    rw [div_le_iff₀ po]
    linarith only [ub,mul_le_mul_of_nonneg_left w.oi (mul_pos pw pw).le]
  · exact ((div_le_iff₀ (hk 0)).mpr w.ba).trans i
  · rw [mul_div_right_comm]
    exact (mul_le_of_le_one_right (pb.le.trans r) v).trans (u.trans i)
  · rw [mul_assoc]
    apply mul_le_mul low _ (by positivity) pt.le
    apply lb.trans
    have h := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hk 9).le : k 10 ≤ k 9+k 10)
      (div_pos pos po).le
    rwa [div_mul_cancel₀ _ po.ne'] at h
  · exact (div_le_iff₀ pw).mpr (by linarith only [w.b])
  exact mul_le_mul ((div_le_iff₀ pw).mpr (by linarith only [w.c])) t
    (by positivity) (hk 2).le

#print axioms log_floor_pos
#print axioms log_window
end
end GlobalEnvZ.Crossing.Net.SlowCore
