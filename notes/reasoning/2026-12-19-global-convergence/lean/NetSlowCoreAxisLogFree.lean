import NetSlowCoreAxisWindowBox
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

theorem log_unrestricted {δ : ℝ} (pw : 0 < W) (pl : 0 < l)
    (pu : 0 < U) (ph : 0 < h) (pd : 0 < δ) :
    ∃ e > 0, ∀ {k : Nine.Rates} {θ ε : ℝ} {S : Set Species} {f g : Species → Copy.Rows},
    (∀ i, 0 < k i) → ExchangeWindow k W → k 10 ≤ W → l ≤ θ →
    Center.Box k θ ε S f g → (∀ z ∈ S, f z 4 ≤ 2*θ) → 0 < ε → ε ≤ e →
    2/k 7 ≤ U →
    (∀ z ∈ S, f z 5 ≤ f z 0 → f z 5 ≤ f z 3 → f z 5 ≤ h → f z 5 ≤ f z 4/θ → -ε ≤ g z 5) →
    ∀ x ∈ S, ∀ i, f x i ≤ Center.weight θ i*e →
    logMean (logCeil W) θ (k 1*Sensor.ratio k/k 10)
      (k 1/k 0) (k 2*Critical.τ k/(k 3+k 4)) ε (f x) < δ := by
  have pp : 0 < logCeil W := pw.trans_le (le_max_left _ _)
  have p : 0 < logBase W*(1/W) := by unfold logBase; positivity
  obtain ⟨L,q,t,H,r,B,e,w⟩ := log_choice pp (log_floor_pos pw pl) p zero_lt_one pu ph
    (by positivity : 0 < δ/2)
  have pq := w.pq
  let K := 4/(U*q)
  have pk : 0 < K := by unfold K; positivity
  obtain ⟨r,pr,small⟩ := log_uniform pw pl (by positivity : 0 < 2*K+1) pu ph pd
  refine ⟨min e r,lt_min w.pos pr,?_⟩
  intro k θ ε S f g hk win o low box bh pe le pj slow x hx i sm
  obtain ⟨s,load⟩ := log_window hk win o pl low box.high
  have j := hk 7
  have el : ε ≤ e := le.trans (min_le_left _ _)
  have m := mul_le_mul_of_nonneg_left (show min e r ≤ e from min_le_left _ _)
    (Center.weight_pos (pl.trans_le low) i).le
  by_cases fast : 2/k 7*2 ≤ U*q
  · have u := w.six hk s box bh pe el load (Or.inr fast) pj p (by positivity) slow x hx i (sm.trans m)
    rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at u
  have bound : k 7 ≤ K := by
    apply (le_div_iff₀ (mul_pos pu pq)).mpr
    rw [div_mul_eq_mul_div,div_le_iff₀ j] at fast
    linarith only [fast]
  apply small hk win o low box bh pe (le.trans (min_le_right _ _)) ?_ pj slow x hx i
    (sm.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Center.weight_pos (pl.trans_le low) i).le))
  intro z hz
  have row : |g z 0-k 7*(f z 5-f z 0)| ≤ ε := box.approx z hz 0 (by decide)
  have b : f z 5-f z 0 ≤ 2 := by linarith only [box.bound z hz 5,box.bound z hz 0]
  linarith only [(abs_le.mp row).2,mul_le_mul_of_nonneg_left b j.le,bound,el,w.one]

#print axioms log_unrestricted
end
end GlobalEnvZ.Crossing.Net.SlowCore
