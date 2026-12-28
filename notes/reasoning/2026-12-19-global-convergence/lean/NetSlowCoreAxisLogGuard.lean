import NetSlowCoreAxisLogReverse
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

theorem LogScale.guard (hk : ∀ i, 0 < k i) (s : LogScale k θ c P p a b)
    {f g : Species → Copy.Rows} (box : Center.Box k θ ε S f g)
    (bh : ∀ z ∈ S, f z 4 ≤ 2*θ) (pe : 0 < ε) (le : ε ≤ 1)
    (load : l ≤ k 1*Sensor.ratio k) (rate : (∀ z ∈ S, g z 0 ≤ C) ∨ 2/k 7*2 ≤ U*q)
    (pl : 0 < L) (large : 2*C + P/c*2 + 1 ≤ L*(l/(12*P)))
    {δ : ℝ} (pj : 2/k 7 ≤ U) (pq : 0 < q) (pt : 0 < t) (gap : t+U*q ≤ δ)
    (small : L*t+2*L*ε ≤ q^2) (cut : (r+ε)/3 ≤ logCut P c (4*(2*P)+2*c) t)
    (z : Species) (hz : z ∈ S)
    (big : δ ≤ logMean P θ p a b ε (f z)+2/k 7*f z 0) :
    r < f z 3 ∧ r < f z 4/θ ∧ r < f z 1 := by
  have bound : t ≤ logMean P θ p a b ε (f z) := by
    by_contra! bad
    rcases rate with rate|fast
    case inr =>
      have j := hk 7
      have e := mul_le_mul_of_nonneg_left (box.bound z hz 0).2 (by positivity : 0 ≤ 2/k 7)
      linarith only [e,fast,gap,big,bad]
    have h := s.upstream box bh pe le load rate pl large z hz
    have m : f z 0 ≤ q := by
      by_contra! gt
      linarith only [h,small,mul_lt_mul_of_pos_left bad pl,pow_le_pow_left₀ pq.le gt.le 2]
    have j := hk 7
    have i := mul_le_mul pj m (box.bound z hz 0).1
      ((by positivity : 0 < 2/k 7).le.trans pj)
    linarith only [big,gap,i,bad]
  have e (i) : (r+ε)/3 < logRead θ ε (f z) i := by
    by_contra! sm
    exact bound.not_gt (s.compare hk box bh pe le pt z hz i (sm.trans cut))
  have a := e 3
  have b := e 2
  have c := e 0
  norm_num [logRead] at a b c
  refine ⟨?_,?_,?_⟩ <;> linarith only [a,b,c]

#print axioms LogScale.guard
end
end GlobalEnvZ.Crossing.Net.SlowCore
