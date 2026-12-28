import NetSlowCoreAxisRate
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

def interiorLimit (W l : ℝ) := centerLimit W+W*(4+4*W)/l

theorem interior_limit_pos (pw : 0 < W) (pl : 0 < l) : 0 < interiorLimit W l := by
  unfold interiorLimit centerLimit centerSlope
  positivity

theorem interior_budget (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (w : ExchangeWindow k W) (o : k 10 ≤ W) (pl : 0 < l) (hi : l ≤ 1-θ)
    (growth : m*(k 9+k 10) ≤ k 8*E*centerLimit W)
    (scarce : k 8*E*interiorLimit W l ≤ ε*(k 9+k 10)) :
    m ≤ ε ∧ k 8*E*Critical.β k*centerCost k m ≤ (ε-m)*(1-θ) := by
  have pw := zero_lt_one.trans_le w.unit
  have d := add_pos (hk 9) (hk 10)
  have n := mul_pos (hk 8) he
  have f := add_pos_of_pos_of_nonneg (add_pos (hk 3) (hk 4)) hm
  have bound : exchangeGain k m ≤ 2*W := by
    apply (div_le_iff₀ f).mpr
    linarith only [w.cd,mul_pos pw (hk 4),mul_nonneg pw.le hm]
  have b : centerCost k m ≤ 4+4*W := by unfold centerCost; linarith only [bound]
  have u : k 8*E*(W*(4+4*W)/l) ≤ (ε-m)*(k 9+k 10) := by
    unfold interiorLimit at scarce
    linarith only [scarce,growth]
  have p : m ≤ ε := sub_nonneg.mp (nonneg_of_mul_nonneg_left
    ((mul_nonneg n.le (by positivity)).trans u) d)
  refine ⟨p,le_trans ?_ (mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr p))⟩
  apply le_of_mul_le_mul_right _ d
  rw [mul_right_comm _ (centerCost k m),mul_assoc (k 8*E),
    show Critical.β k*(k 9+k 10) = k 10 from div_mul_cancel₀ _ d.ne']
  rw [← mul_div_assoc,div_le_iff₀ pl] at u
  linarith only [u,mul_le_mul_of_nonneg_left
    (mul_le_mul o b (center_pos hk hm).1.le pw.le) n.le]

#print axioms interior_limit_pos
#print axioms interior_budget
end
end GlobalEnvZ.Crossing.Net.SlowCore
