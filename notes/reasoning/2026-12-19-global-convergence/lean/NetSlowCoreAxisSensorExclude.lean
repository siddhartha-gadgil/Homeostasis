import NetSlowCoreAxisSensorChoice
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

set_option maxHeartbeats 2400000 in
theorem interior_exclude (pw : 0 < W) (pl : 0 < l) (pu : 0 < U) :
    ∃ e > 0, ∀ {k : Nine.Rates} {m E Q R θ c M : ℝ} {v : Species} {S : Set Species},
      InteriorData k m E R θ c M v S → 0 < m → (∀ u ∈ S, u 0 ≤ Q) → 0 < Q → ExchangeWindow k W → k 10 ≤ W →
      l ≤ θ → l ≤ 1-θ → 2/k 7 ≤ U →
      m*(k 9+k 10) ≤ k 8*Q*centerLimit W →
      k 8*Q*interiorLimit W l ≤ e*(k 9+k 10) → 32*k 8*Q ≤ l*(k 9+k 10) →
      ∀ x ∈ S, ∀ i, Center.deficit k θ c v x i = 0 → Center.speed k θ c m E R x i = 0 →
      False := by
  obtain ⟨ν,a,pv,sv,h,y,pa,ha,pd,low⟩ := sensor_choice pw pl
  obtain ⟨r,pr,near⟩ := interior_mobile pw pl (by positivity : 0 < ν/4)
  let t := r/Real.exp (sensorCap W l/a)
  have pt : 0 < t := div_pos pr (Real.exp_pos _)
  obtain ⟨b,pb,demand⟩ := interior_necessary pw pl pu zero_lt_one
  obtain ⟨f,pf,small⟩ := interior_uniform pw pl pu pt
  let e := min 1 (min r (min t (min b f)))
  have pe : 0 < e := by unfold e; positivity
  have lim : e ≤ e := le_rfl
  simp only [e,le_min_iff] at lim
  obtain ⟨one,er,et,eb,ef⟩ := lim
  refine ⟨e,pe,?_⟩
  intro k m E Q R θ c M v S st hm cap he w o lo hi j growth scarce input x hx i z flat
  have big := (demand st hm cap he w o lo hi j pe eb growth scarce x hx i z flat).1
  have sm := small st cap he w o lo hi j pe ef growth scarce x hx i z
  have box := (st.physical cap he w o pl hi pe one growth scarce).1
  apply big.not_ge
  apply st.recover w o pl lo hi pe one et pa ha box
    (st.margin w pv sv h y pd low) cap input ?_ hx sm.le
  intro u hu h
  apply near st cap he w o lo hi pe er growth scarce u hu
  rwa [show t*Real.exp (sensorCap W l/a) = r from div_mul_cancel₀ _ (Real.exp_pos _).ne'] at h

#print axioms interior_exclude
end
end GlobalEnvZ.Crossing.Net.SlowCore
