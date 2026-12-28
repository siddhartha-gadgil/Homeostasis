import NetSlowCoreAxisLogChoice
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

set_option maxHeartbeats 2400000 in
theorem LogChoice.six {δ : ℝ} (w : LogChoice P c l C U h δ L q t H r B e)
    (hk : ∀ i, 0 < k i) (s : LogScale k θ c P p a b)
    {f g : Species → Copy.Rows} (box : Center.Box k θ ε S f g)
    (bh : ∀ z ∈ S, f z 4 ≤ 2*θ) (pe : 0 < ε) (le : ε ≤ e)
    (load : l ≤ k 1*Sensor.ratio k) (rate : (∀ z ∈ S, g z 0 ≤ C) ∨ 2/k 7*2 ≤ U*q)
    (pj : 2/k 7 ≤ U) (pl : 0 < l) (pd : 0 < δ)
    (slow : ∀ z ∈ S, f z 5 ≤ f z 0 → f z 5 ≤ f z 3 → f z 5 ≤ h → f z 5 ≤ f z 4/θ → -ε ≤ g z 5)
    (x : Species) (hx : x ∈ S) (i : Copy.Row) (sm : f x i ≤ Center.weight θ i*e) :
    logMean P θ p a b ε (f x) < 2*δ := by
  have j := hk 7
  have pb := (by positivity : 0 < 2/k 7).trans_le (pj.trans w.speed)
  have pp := zero_lt_one.trans_le s.unit
  have pt := s.cp.trans_le s.theta
  have cut : (H+ε)/3 ≤ logCut P c (4*(2*P)+2*c) t := by linarith only [le,w.cut]
  have small : L*t+2*L*ε ≤ q^2 := by
    linarith only [w.small,mul_le_mul_of_nonneg_left le w.pl.le]
  have guard := s.guard hk box bh pe (le.trans w.one) load rate w.pl w.large pj
    w.pq w.pt w.gap small cut
  have rev (u : min (f x 0) (f x 5) ≤ e) : logMean P θ p a b ε (f x) < 2*δ := by
    apply s.reverse box bh pe (le.trans w.one) load j
      (fun z hz v t m => slow z hz v t (m.trans w.slow)) pd (pj.trans w.speed)
      (show 1+2/k 7*2 ≤ B*r by linarith only [pj,w.penalty]) _ x hx
      ((mul_le_mul_of_nonneg_left u pb.le).trans w.tiny)
    intro z hz big
    obtain ⟨u,y,v⟩ := guard z hz big
    refine ⟨w.rh.trans u.le,w.rh.trans y.le,?_⟩
    linarith only [w.strict,mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 1+2*B),
      mul_le_mul_of_nonneg_left v.le (by positivity : 0 ≤ l/(12*P))]
  have mid (n : Fin 4) (u : logRead θ ε (f x) n ≤ (H+ε)/3) :
      logMean P θ p a b ε (f x) < 2*δ := by
    have m := s.compare hk box bh pe (le.trans w.one) w.pt x hx n (u.trans cut)
    have pu := (by positivity : 0 < 2/k 7).trans_le pj
    linarith only [m,w.gap,mul_pos pu w.pq,pd]
  fin_cases i <;> norm_num [Center.weight] at sm
  · exact rev ((min_le_left _ _).trans sm)
  · apply mid 2; norm_num [logRead]; linarith only [sm,w.eh]
  · apply mid 1; norm_num [logRead]; linarith only [sm,w.eh]
  · apply mid 3; norm_num [logRead]; linarith only [sm,w.eh]
  · apply mid 0
    have u : f x 4/θ ≤ e := (div_le_iff₀ pt).mpr (by linarith only [sm])
    norm_num [logRead]
    linarith only [u,w.eh]
  exact rev ((min_le_right _ _).trans sm)

#print axioms LogChoice.six
end
end GlobalEnvZ.Crossing.Net.SlowCore
