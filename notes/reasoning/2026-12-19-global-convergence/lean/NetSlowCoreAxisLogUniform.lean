import NetSlowCoreAxisLogSix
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

theorem log_uniform {δ : ℝ} (pw : 0 < W) (pl : 0 < l) (pc : 0 < C)
    (pu : 0 < U) (ph : 0 < h) (pd : 0 < δ) :
    ∃ e > 0, ∀ {k : Nine.Rates} {θ ε : ℝ} {S : Set Species} {f g : Species → Copy.Rows},
    (∀ i, 0 < k i) → ExchangeWindow k W → k 10 ≤ W → l ≤ θ →
    Center.Box k θ ε S f g → (∀ z ∈ S, f z 4 ≤ 2*θ) → 0 < ε → ε ≤ e →
    (∀ z ∈ S, g z 0 ≤ C) → 2/k 7 ≤ U →
    (∀ z ∈ S, f z 5 ≤ f z 0 → f z 5 ≤ f z 3 → f z 5 ≤ h → f z 5 ≤ f z 4/θ → -ε ≤ g z 5) →
    ∀ x ∈ S, ∀ i, f x i ≤ Center.weight θ i*e →
    logMean (logCeil W) θ (k 1*Sensor.ratio k/k 10)
      (k 1/k 0) (k 2*Critical.τ k/(k 3+k 4)) ε (f x) < δ := by
  have pp : 0 < logCeil W := pw.trans_le (le_max_left _ _)
  have p : 0 < logBase W*(1/W) := by unfold logBase; positivity
  obtain ⟨L,q,t,H,r,B,e,w⟩ := log_choice pp (log_floor_pos pw pl) p pc pu ph
    (by positivity : 0 < δ/2)
  refine ⟨e,w.pos,?_⟩
  intro k θ ε S f g hk win o low box bh pe le rate pj slow x hx i sm
  obtain ⟨s,load⟩ := log_window hk win o pl low box.high
  have u := w.six hk s box bh pe le load (Or.inl rate) pj p (by positivity) slow x hx i sm
  rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at u

#print axioms log_uniform
end
end GlobalEnvZ.Crossing.Net.SlowCore
