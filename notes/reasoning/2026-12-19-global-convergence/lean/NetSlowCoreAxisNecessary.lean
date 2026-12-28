import NetSlowCoreAxisNear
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

theorem interior_necessary {δ : ℝ} (pw : 0 < W) (pl : 0 < l) (pu : 0 < U) (pd : 0 < δ) :
    ∃ e > 0, ∀ {k : Nine.Rates} {m E Q R θ c M ε : ℝ} {v : Species} {S : Set Species},
      InteriorData k m E R θ c M v S → 0 < m → (∀ u ∈ S, u 0 ≤ Q) → 0 < Q → ExchangeWindow k W → k 10 ≤ W →
      l ≤ θ → l ≤ 1-θ → 2/k 7 ≤ U → 0 < ε → ε ≤ e →
      m*(k 9+k 10) ≤ k 8*Q*centerLimit W →
      k 8*Q*interiorLimit W l ≤ ε*(k 9+k 10) →
      ∀ x ∈ S, ∀ i, Center.deficit k θ c v x i = 0 → Center.speed k θ c m E R x i = 0 →
        1/2 < c*(x-v) 7 ∧ |c*mobile (x-v)| ≤ δ := by
  obtain ⟨t,pt,near⟩ := interior_penalty pw pl (by positivity : 0 < min (l/2) (l*δ))
  obtain ⟨e,pe,small⟩ := interior_uniform pw pl pu pt
  refine ⟨min e t,lt_min pe pt,?_⟩
  intro k m E Q R θ c M ε v S st hm cap he w o lo hi pj p le growth scarce x hx i z flat
  have sm := small st cap he w o lo hi pj p (le.trans (min_le_left _ _)) growth scarce x hx i z
  obtain ⟨q,r⟩ := near st cap he w o lo hi p (le.trans (min_le_right _ _)) growth scarce x hx sm.le
  refine ⟨st.demand hm hx i z flat ((q.trans (min_le_left _ _)).trans (by linarith only [hi])),?_⟩
  apply le_of_mul_le_mul_left _ (pl.trans_le hi)
  rw [← abs_of_pos (pl.trans_le hi),← abs_mul,st.mobile_eq hx,abs_of_pos (pl.trans_le hi)]
  have b := mul_le_mul_of_nonneg_right hi pd.le
  exact abs_le.mpr ⟨by linarith only [b,q.trans (min_le_right _ _),(st.range hx 3).1],
    by linarith only [b,r.trans (min_le_right _ _),(st.range hx 0).1]⟩

#print axioms interior_necessary
end
end GlobalEnvZ.Crossing.Net.SlowCore
