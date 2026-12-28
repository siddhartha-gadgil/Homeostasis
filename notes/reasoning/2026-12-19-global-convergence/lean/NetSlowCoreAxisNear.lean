import NetSlowCoreAxisDemand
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

def interiorPenalty (W l : ℝ) :=
  (2*interiorRate W+logCeil W/logFloor W l*2+1)/(logBase W*(1/W)/(12*logCeil W))

theorem interior_penalty {δ : ℝ} (pw : 0 < W) (pl : 0 < l) (pd : 0 < δ) :
    ∃ t > 0, ∀ {k : Nine.Rates} {m E Q R θ c M ε : ℝ} {v : Species} {S : Set Species},
      InteriorData k m E R θ c M v S → (∀ u ∈ S, u 0 ≤ Q) → 0 < Q → ExchangeWindow k W → k 10 ≤ W →
      l ≤ θ → l ≤ 1-θ → 0 < ε → ε ≤ t →
      m*(k 9+k 10) ≤ k 8*Q*centerLimit W →
      k 8*Q*interiorLimit W l ≤ ε*(k 9+k 10) →
      ∀ x ∈ S, interiorMean W θ ε c k v x ≤ t →
      Center.deficit k θ c v x 0 ≤ δ ∧ Center.deficit k θ c v x 3 ≤ δ := by
  let L := interiorPenalty W l
  have pp : 0 < logCeil W := pw.trans_le (le_max_left _ _)
  have pc := log_floor_pos pw pl
  have pr := interior_rate_pos pw
  have pb : 0 < logBase W := by unfold logBase; positivity
  have pa : 0 < logBase W*(1/W)/(12*logCeil W) := by positivity
  have pL : 0 < L := by unfold L interiorPenalty; positivity
  have large : 2*interiorRate W+logCeil W/logFloor W l*2+1 ≤
      L*(logBase W*(1/W)/(12*logCeil W)) := (div_mul_cancel₀ _ pa.ne').ge
  let t := min 1 (min (δ^2/(3*L)) (logFloor W l*δ/(12*logCeil W)))
  have pt : 0 < t := by unfold t; positivity
  have b : t ≤ min (δ^2/(3*L)) (logFloor W l*δ/(12*logCeil W)) := min_le_right _ _
  refine ⟨t,pt,?_⟩
  intro k m E Q R θ c M ε v S st cap he w o lo hi pe le growth scarce x hx sm
  have one := le.trans (show t ≤ 1 from min_le_left _ _)
  obtain ⟨box,bh,rate,_⟩ := st.physical cap he w o pl hi pe one growth scarce
  obtain ⟨s,load⟩ := log_window st.pos w o pl lo st.high.le
  unfold interiorMean at sm
  constructor
  · have e := s.upstream box bh pe one load rate pL large x hx
    have u := (le_div_iff₀ (by positivity)).mp (b.trans (min_le_left _ _))
    by_contra! gt
    linarith only [e,u,mul_le_mul_of_nonneg_left le pL.le,
      mul_le_mul_of_nonneg_left sm pL.le,pow_lt_pow_left₀ gt pd.le (by decide : (2:ℕ) ≠ 0)]
  have e := (s.mean pe one (box.bound x hx) (bh x hx)).2.2 3
  norm_num [logRead] at e
  have u := (le_div_iff₀ (by positivity)).mp (b.trans (min_le_right _ _))
  apply le_of_mul_le_mul_left _ pc
  linarith only [e,u,mul_le_mul_of_nonneg_left sm pp.le,mul_pos pc pe]

#print axioms interior_penalty
end
end GlobalEnvZ.Crossing.Net.SlowCore
