import NetSlowCoreAxisSensorBarrier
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
variable {ν : ℝ}

theorem sensor_choice (pw : 0 < W) (pl : 0 < l) :
    ∃ ν a : ℝ, 0 < ν ∧ ν ≤ 1 ∧ 2*ν*W ≤ 1 ∧ 2*ν*W^4 ≤ 1 ∧
      0 < a ∧ a ≤ 1/4 ∧ 0 < a*sensorSlope W l ∧ 16*(a*sensorSlope W l)*W ≤ ν := by
  have pp : 0 < logCeil W := pw.trans_le (le_max_left _ _)
  have pc := log_floor_pos pw pl
  have ps : 0 < sensorSlope W l := by unfold sensorSlope; positivity
  let ν := min 1 (min (1/(2*W)) (1/(2*W^4)))
  have pv : 0 < ν := by unfold ν; positivity
  have h : ν ≤ min (1/(2*W)) (1/(2*W^4)) := min_le_right _ _
  let a := min (1/4) (ν/(16*sensorSlope W l*W))
  have pa : 0 < a := by unfold a; positivity
  refine ⟨ν,a,pv,min_le_left _ _,?_,?_,pa,min_le_left _ _,mul_pos pa ps,?_⟩
  · linarith only [(le_div_iff₀ (by positivity)).mp (h.trans (min_le_left _ _))]
  · linarith only [(le_div_iff₀ (by positivity)).mp (h.trans (min_le_right _ _))]
  have b : a ≤ ν/(16*sensorSlope W l*W) := min_le_right _ _
  linarith only [(le_div_iff₀ (by positivity)).mp b]

theorem interior_mobile {δ : ℝ} (pw : 0 < W) (pl : 0 < l) (pd : 0 < δ) :
    ∃ t > 0, ∀ {k : Nine.Rates} {m E Q R θ c M ε : ℝ} {v : Species} {S : Set Species},
      InteriorData k m E R θ c M v S → (∀ u ∈ S, u 0 ≤ Q) → 0 < Q → ExchangeWindow k W → k 10 ≤ W →
      l ≤ θ → l ≤ 1-θ → 0 < ε → ε ≤ t →
      m*(k 9+k 10) ≤ k 8*Q*centerLimit W →
      k 8*Q*interiorLimit W l ≤ ε*(k 9+k 10) →
      ∀ x ∈ S, interiorMean W θ ε c k v x ≤ t → |c*mobile (x-v)| ≤ δ := by
  obtain ⟨t,pt,h⟩ := interior_penalty pw pl (mul_pos pl pd)
  refine ⟨t,pt,?_⟩
  intro k m E Q R θ c M ε v S st cap he w o lo hi pe le growth scarce x hx sm
  obtain ⟨q,r⟩ := h st cap he w o lo hi pe le growth scarce x hx sm
  apply le_of_mul_le_mul_left _ (pl.trans_le hi)
  rw [← abs_of_pos (pl.trans_le hi),← abs_mul,st.mobile_eq hx,abs_of_pos (pl.trans_le hi)]
  have b := mul_le_mul_of_nonneg_right hi pd.le
  exact abs_le.mpr ⟨by linarith only [b,q,(st.range hx 3).1],
    by linarith only [b,r,(st.range hx 0).1]⟩

#print axioms sensor_choice
#print axioms interior_mobile
end
end GlobalEnvZ.Crossing.Net.SlowCore
