import NetSlowCoreAxisLogPeak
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

set_option maxHeartbeats 2000000 in
theorem LogScale.reverse (s : LogScale k θ c P p a b)
    {f g : Species → Copy.Rows} {δ : ℝ} (box : Center.Box k θ ε S f g)
    (bh : ∀ z ∈ S, f z 4 ≤ 2*θ) (pe : 0 < ε) (le : ε ≤ 1)
    (load : l ≤ k 1*Sensor.ratio k) (pj : 0 < k 7)
    (slow : ∀ z ∈ S, f z 5 ≤ f z 0 → f z 5 ≤ f z 3 → f z 5 ≤ r → f z 5 ≤ f z 4/θ → -ε ≤ g z 5)
    (pd : 0 < δ) (pl : 2/k 7 ≤ L) (large : 1+2/k 7*2 ≤ L*r)
    (guard : ∀ z ∈ S, δ ≤ logMean P θ p a b ε (f z)+2/k 7*f z 0 →
      r ≤ f z 3 ∧ r ≤ f z 4/θ ∧ 2*r+(1+2*L)*ε < l/(12*P)*f z 1)
    (x : Species) (hx : x ∈ S) (sm : L*min (f x 0) (f x 5) ≤ δ) :
    logMean P θ p a b ε (f x) < 2*δ := by
  let D := fun z => logMean P θ p a b ε (f z)
  let M := fun z => min (f z 0) (f z 5)
  let F := fun z => D z+2/k 7*f z 0-L*M z
  have cont := box.cont
  have cd : Continuous D := by
    have cf (j : Fin 4) : Continuous (fun z => logRead θ ε (f z) j) := by
      fin_cases j <;> norm_num [logRead] <;> fun_prop
    exact Continuous.div_const (continuous_finsetSum _ (fun j _ =>
      continuous_const.mul (cf j))) _
  have cc : Continuous F := by unfold F M; fun_prop
  obtain ⟨z,hz,mx⟩ := box.compact.exists_isMaxOn ⟨x,hx⟩ cc.continuousOn
  have pp : 0 < 2/k 7 := by positivity
  have lp := pp.trans_le pl
  by_contra! bad
  have big : δ ≤ F z := by
    apply le_trans _ (show F x ≤ F z from mx hx)
    unfold F M D
    linarith only [bad,sm,mul_nonneg pp.le (box.bound x hx 0).1]
  unfold F at big
  obtain ⟨i,hi⟩ := (s.mean pe le (box.bound z hz) (bh z hz)).2.1
  have top : D z ≤ 1 := hi.trans (log_read_bounds (s.cp.trans_le s.theta) le
    (box.bound z hz) (bh z hz) i).2
  have mz : M z ≤ r := by
    apply le_of_mul_le_mul_left _ lp
    linarith only [big,top,large,pd,mul_le_mul_of_nonneg_left (box.bound z hz 0).2 pp.le]
  have mn : 0 ≤ M z := le_min (box.bound z hz 0).1 (box.bound z hz 5).1
  obtain ⟨t,rh,u⟩ := guard z hz (big.trans (sub_le_self _ (mul_nonneg lp.le mn)))
  obtain ⟨y,hy,mem,dy⟩ := box.path z hz
  have st := transfer_stationary (J := k 7) lp
    (log_path (X := fun t => f (y t)) ε θ p a b P dy).1 (dy 0) (dy 5)
    (show ∀ t, F (y t) ≤ F (y 0) from fun t => by rw [hy]; exact mx (mem t))
  simp only [hy] at st
  have sl := (s.slope load pe le (box.bound z hz) (bh z hz) (box.approx z hz)).2
  have row : |g z 0-k 7*(f z 5-f z 0)| ≤ ε := box.approx z hz 0 (by decide)
  have v : f z 5 ≤ f z 0 → -ε ≤ g z 5 := by
    intro h
    have m := (min_eq_right h).symm.le.trans mz
    exact slow z hz h (m.trans t) m (m.trans rh)
  exact u.not_ge ((transfer_peak (box.bound z hz 0).1 pj pl pe.le sl row v st).trans
    (by change 2*M z+_ ≤ _; linarith only [mz]))

#print axioms LogScale.reverse
end
end GlobalEnvZ.Crossing.Net.SlowCore
