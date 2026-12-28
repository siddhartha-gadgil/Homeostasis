import NetSlowCoreAxisLogMean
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

set_option maxHeartbeats 1800000 in
theorem LogScale.compare (hk : ∀ i, 0 < k i) (s : LogScale k θ c P p a b)
    {f g : Species → Copy.Rows} {δ : ℝ} (box : Center.Box k θ ε S f g)
    (bh : ∀ z ∈ S, f z 4 ≤ 2*θ) (pe : 0 < ε) (le : ε ≤ 1) (pd : 0 < δ)
    (x : Species) (hx : x ∈ S) (i : Fin 4)
    (sm : logRead θ ε (f x) i ≤ logCut P c (4*(2*P)+2*c) δ) :
    logMean P θ p a b ε (f x) < δ := by
  have pp := zero_lt_one.trans_le s.unit
  have pc := s.cp
  have rb z hz := log_read_bounds (pc.trans_le s.theta) le (box.bound z hz) (bh z hz)
  have pf z hz j := lt_of_lt_of_le (by positivity : 0 < ε/3) (rb z hz j).1
  have ch z hz := s.chain hk pe le (box.bound z hz) (bh z hz) (box.approx z hz)
  have mn z hz := s.mean pe le (box.bound z hz) (bh z hz)
  have cf (j : Fin 4) : Continuous (fun z => logRead θ ε (f z) j) := by
    have cont := box.cont
    fin_cases j <;> norm_num [logRead] <;> fun_prop
  refine log_compare (p := logMass θ p a b) (f := fun z => logRead θ ε (f z))
    (g := fun z => logRead θ 0 (g z)) (D := fun z => logMean P θ p a b ε (f z))
    (d := fun z => logMean P θ p a b 0 (g z)) (L := 4*(2*P)+2*c)
    pp pc (by positivity) pd (fun j => (s.bounds j).1) (fun j => (s.bounds j).2)
    box.compact (fun j => (cf j).continuousOn) ?_ ?_ pf (fun z hz j => (rb z hz j).2)
    (fun z hz => (mn z hz).1) (fun z hz => (mn z hz).2.1)
    (fun z hz => (ch z hz).2.trans (by linarith only [s.unit,pc]))
    (fun z hz => log_dissipation pc (pf z hz) (ch z hz).1) x hx i sm
  · unfold logMean
    exact (Continuous.div_const (continuous_finsetSum _ (fun j _ =>
      continuous_const.mul (cf j))) _).continuousOn
  intro z hz
  obtain ⟨y,hy,mem,dy⟩ := box.path z hz
  exact ⟨y,hy,mem,log_path (X := fun t => f (y t)) ε θ p a b P dy⟩

#print axioms LogScale.compare
end
end GlobalEnvZ.Crossing.Net.SlowCore
