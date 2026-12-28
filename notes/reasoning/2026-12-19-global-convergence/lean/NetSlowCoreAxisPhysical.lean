import NetSlowCoreAxisBudget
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
variable {ι : ℝ}

def interiorMean (W θ ε c : ℝ) (k : Nine.Rates) (v u : Species) :=
  logMean (logCeil W) θ (k 1*Sensor.ratio k/k 10)
    (k 1/k 0) (k 2*Critical.τ k/(k 3+k 4)) ε (Center.deficit k θ c v u)

def interiorRate (W : ℝ) := 2*pulseLimit W+1

theorem interior_rate_pos (pw : 0 < W) : 0 < interiorRate W := by
  unfold interiorRate pulseLimit axisCeiling
  positivity

theorem InteriorData.physical (st : InteriorData k m E R θ c M v S)
    (cap : ∀ u ∈ S, u 0 ≤ Q) (he : 0 < Q) (w : ExchangeWindow k W) (o : k 10 ≤ W)
    (pl : 0 < l) (hi : l ≤ 1-θ) (pe : 0 < ε) (le : ε ≤ 1)
    (growth : m*(k 9+k 10) ≤ k 8*Q*centerLimit W)
    (scarce : k 8*Q*interiorLimit W l ≤ ε*(k 9+k 10)) :
    let f := Center.deficit k θ c v
    let g := Center.speed k θ c m E R
    Center.Box k θ ε S f g ∧ (∀ z ∈ S, f z 4 ≤ 2*θ) ∧
    (∀ z ∈ S, g z 0 ≤ interiorRate W) ∧
    (∀ z ∈ S, f z 5 ≤ f z 0 → f z 5 ≤ f z 3 → f z 5 ≤ l → -ε ≤ g z 5) := by
  obtain ⟨b,h⟩ := interior_budget st.pos st.growth he w o pl hi growth scarce
  have g : m ≤ axisCeiling W := by
    unfold axisCeiling
    linarith only [b,le,w.unit,sq_nonneg W]
  have t := pulse_limit st.pos st.growth w o g
  refine ⟨st.box cap h pe.le,fun z hz => (st.range hz 4).2,?_,
    fun z hz a b r => st.slow cap h hz a b (r.trans hi)⟩
  intro z hz
  unfold interiorRate
  linarith only [st.rate cap h pe.le hz,t,le]

theorem interior_uniform {δ : ℝ} (pw : 0 < W) (pl : 0 < l) (pu : 0 < U) (pd : 0 < δ) :
    ∃ e > 0, ∀ {k : Nine.Rates} {m E Q R θ c M ε : ℝ} {v : Species} {S : Set Species},
      InteriorData k m E R θ c M v S → (∀ u ∈ S, u 0 ≤ Q) → 0 < Q → ExchangeWindow k W → k 10 ≤ W →
      l ≤ θ → l ≤ 1-θ → 2/k 7 ≤ U → 0 < ε → ε ≤ e →
      m*(k 9+k 10) ≤ k 8*Q*centerLimit W →
      k 8*Q*interiorLimit W l ≤ ε*(k 9+k 10) →
      ∀ x ∈ S, ∀ i, Center.deficit k θ c v x i = 0 → interiorMean W θ ε c k v x < δ := by
  obtain ⟨e,pe,h⟩ := log_uniform pw pl (interior_rate_pos pw) pu pl pd
  refine ⟨min e 1,lt_min pe zero_lt_one,?_⟩
  intro k m E Q R θ c M ε v S st cap he w o lo hi pj p le growth scarce x hx i eq
  obtain ⟨box,bh,rate,slow⟩ := st.physical cap he w o pl hi p
    (le.trans (min_le_right _ _)) growth scarce
  apply h st.pos w o lo box bh p (le.trans (min_le_left _ _)) rate pj (fun z hz a b r _ => slow z hz a b r) x hx i
  rw [eq]
  exact (mul_pos (Center.weight_pos st.low i) pe).le

#print axioms interior_rate_pos
#print axioms InteriorData.physical
#print axioms interior_uniform
end
end GlobalEnvZ.Crossing.Net.SlowCore
