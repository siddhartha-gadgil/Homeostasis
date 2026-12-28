import NetSlowCoreAxisBox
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
variable (st : InteriorData k m E R θ c M v S)
include st

theorem InteriorData.rate (cap : ∀ u ∈ S, u 0 ≤ Q) (budget : k 8*Q*Critical.β k*centerCost k m ≤ (ε-m)*(1-θ))
    (pe : 0 ≤ ε) (hu : u ∈ S) :
    Center.speed k θ c m E R u 0 ≤ 2*pulseCost k m+ε := by
  have b := (pulse_rate st.pos st.growth st.core st.steady st.totals
    (fun z hz => (st.pools hz).2) (fun z hz => (st.pools hz).1) hu).2.1
  have j := st.pos 7
  have g := sub_pos.mpr st.high
  rw [abs_mul,abs_of_pos (add_pos_of_pos_of_nonneg j st.growth)] at b
  have cm : k 7*|(u-v) 5| ≤ pulseCost k m*(2*M/(1-θ)) := by
    linarith only [b,mul_nonneg st.growth (abs_nonneg ((u-v) 5))]
  have t := mul_le_mul_of_nonneg_left cm (mul_nonneg (abs_nonneg c) g.le)
  have eq : |c| *(1-θ)*(pulseCost k m*(2*M/(1-θ))) = 2*pulseCost k m := by
    field_simp
    linear_combination pulseCost k m*st.scale
  rw [eq] at t
  let X := Center.deficit k θ c v u
  have field_eq : Center.field k θ 0 0 X 0 = -(c*(1-θ)*(k 7*(u-v) 5)) := by
    norm_num [X,Center.field,Center.deficit,row,Center.weight,Copy.lift]
    ring
  have f : Center.field k θ 0 0 X 0 ≤ 2*pulseCost k m := by
    apply (le_abs_self _).trans
    rw [field_eq,abs_neg,abs_mul,abs_mul c,abs_mul (k 7),abs_of_pos g,abs_of_pos j]
    exact t
  have h := (abs_le.mp ((st.box cap budget pe).approx u hu 0 (by decide))).2
  unfold X at f
  linarith only [h,f]

#print axioms InteriorData.rate
end
end GlobalEnvZ.Crossing.Net.SlowCore
