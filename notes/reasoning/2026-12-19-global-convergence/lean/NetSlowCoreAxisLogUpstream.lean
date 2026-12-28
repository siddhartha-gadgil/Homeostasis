import NetSlowCoreAxisLogSlope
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

theorem LogScale.upstream (s : LogScale k θ c P p a b)
    {f g : Species → Copy.Rows} (box : Center.Box k θ ε S f g)
    (bh : ∀ z ∈ S, f z 4 ≤ 2*θ) (pe : 0 < ε) (le : ε ≤ 1)
    (load : l ≤ k 1*Sensor.ratio k) (rate : ∀ z ∈ S, g z 0 ≤ C)
    (pl : 0 < L) (large : 2*C + P/c*2 + 1 ≤ L*(l/(12*P)))
    (x : Species) (hx : x ∈ S) :
    (f x 0)^2 ≤ L*logMean P θ p a b ε (f x) + 2*L*ε := by
  have pair : Center.Pair S (fun z => f z 0) (fun z => logMean P θ p a b ε (f z))
      (fun z => g z 0) (fun z => logMean P θ p a b 0 (g z)) := by
    refine ⟨box.compact,(box.cont 0).continuousOn,?_,?_⟩
    · have cf (j : Fin 4) : Continuous (fun z => logRead θ ε (f z) j) := by
        have cont := box.cont
        fin_cases j <;> norm_num [logRead] <;> fun_prop
      unfold logMean
      exact (Continuous.div_const (continuous_finsetSum _ (fun j _ =>
        continuous_const.mul (cf j))) _).continuousOn
    intro z hz
    obtain ⟨y,hy,mem,dy⟩ := box.path z hz
    exact ⟨y,hy,mem,dy 0,(log_path (X := fun t => f (y t)) ε θ p a b P dy).1⟩
  exact pair.upstream (by norm_num : (0:ℝ)<2) pl
    (div_nonneg (zero_le_one.trans s.unit) s.cp.le) pe.le large (fun z hz => box.bound z hz 0)
    (fun z hz => (s.mean pe le (box.bound z hz) (bh z hz)).1.le) rate
    (fun z hz => (s.slope load pe le (box.bound z hz) (bh z hz) (box.approx z hz)).1) x hx

#print axioms LogScale.upstream
end
end GlobalEnvZ.Crossing.Net.SlowCore
