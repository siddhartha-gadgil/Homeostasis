import NetSlowCoreAxisTimeSpread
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


open Critical.Copy Critical.Copy.Passage
variable {δ : ℝ}

theorem time_uniform (pw : 0 < W) (pu : 0 < U) :
    ∃ T > 0, ∃ p > 0, ∃ e > 0, ∀ {k : Nine.Rates} {X V : ℝ → Copy.Rows},
    (∀ i, 0 < k i) → ExchangeWindow k W → k 10 ≤ W → 2/k 7 ≤ U →
    TimeCopy k T p X V → (∀ i j, X (-T) i-X (-T) j ≤ 1) →
    ∀ i j, X 0 i-X 0 j < 1-e := by
  obtain ⟨e,pe,h⟩ := time_spread pw pu
  let T := 8/e
  have pt : 0 < T := by unfold T; positivity
  let ε := e/(8*T+2)
  have ep : 0 < ε := by unfold ε; positivity
  let p := ε/(1+W*W)
  have pp : 0 < p := by unfold p; positivity
  have et : ε*(8*T+2) = e := div_mul_cancel₀ _ (by positivity)
  have eq : p*(1+W*W) = ε := div_mul_cancel₀ _ (by positivity)
  have le : p ≤ ε := by linarith only [eq,mul_pos pp (mul_pos pw pw)]
  have small : 4/T+ε ≤ e := by
    have t : 4/T = e/2 := by unfold T; field_simp; ring
    linarith only [t,et,mul_pos ep pt]
  refine ⟨T,pt,p,pp,e,pe,?_⟩
  intro k X V hk w o j copy
  have b := log_ratio hk w
  have bound : k 1*Sensor.ratio k ≤ W*W :=
    b.2.2.2.2.le.trans (mul_le_mul b.2.1 w.f (hk 4).le pw.le)
  apply h hk w o j pt pp.le ep ?_ small ?_ copy
  · rw [abs_of_pos (mul_pos (mul_pos (hk 1) (Critical.coeff hk).1) pp)]
    linarith only [eq,mul_le_mul_of_nonneg_right bound pp.le]
  linarith only [le,et]

#print axioms time_uniform
end
end GlobalEnvZ.Crossing.Net.SlowCore
