import NetSlowCoreAxisPassageBound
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

def passageSize (P : ℝ) := P*(P+P^2)*P^2
def passageBudget (P q : ℝ) := outputLimit P+P^5*passageCap P q

theorem passage_dose (hk : ∀ i, 0 < k i) (win : ExchangeWindow k P)
    (o : k 10 ≤ P) (he : 0 < E) (pq : 0 < q) (pd : 0 < δ) (ld : δ ≤ 1)
    (dose : k 8*E < δ/(2*passageBudget P q*passageSize P)*(k 9+k 10)) :
    E ≤ Growth.Y k ∧ passageBudget P q*E ≤ δ*Growth.Y k/2 := by
  have p := zero_lt_one.trans_le win.unit
  have ps : 0 < passageSize P := by unfold passageSize; positivity
  have pc : 0 < passageCap P q := by unfold passageCap passageCost; positivity
  have y := Growth.Y_pos hk
  have ly := window_output hk win y.le (show Growth.Y k ≤ P*Growth.Y k by
    linarith only [mul_le_mul_of_nonneg_right win.unit y.le])
  have b : 1 ≤ passageBudget P q := by
    unfold passageBudget
    linarith only [ly.1,mul_pos (pow_pos p 5) pc]
  have pb := zero_lt_one.trans_le b
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)] at dose
  have r : k 9+k 10 ≤ passageSize P*(k 8*Growth.Y k) := setpoint_reverse hk win o
  have u : passageBudget P q*E ≤ δ*Growth.Y k/2 := by
    apply le_of_mul_le_mul_left _ (mul_pos ps (hk 8))
    linarith only [dose,mul_le_mul_of_nonneg_left r pd.le]
  exact ⟨by linarith only [u,mul_le_mul_of_nonneg_right ld y.le,
    mul_le_mul_of_nonneg_right b he.le,y],u⟩

theorem passage_step (hk : ∀ i, 0 < k i) (win : ExchangeWindow k P)
    (o : k 10 ≤ P) (hd : d ≤ 1) :
    d*(k 8*Critical.β k*Growth.Y k) ≤ P^5 := by
  have p := zero_lt_one.trans_le win.unit
  have b := (Critical.coeff hk).2.2.1
  have r : Critical.β k*(k 9+k 10) = k 10 := div_mul_cancel₀ _ (add_pos (hk 9) (hk 10)).ne'
  apply (mul_le_of_le_one_left (mul_pos (Critical.coeff hk).2.2.2 (Growth.Y_pos hk)).le hd).trans
  linarith only [mul_le_mul_of_nonneg_left (setpoint_upper hk win) b.le,
    congrArg (fun x => P^4*x) r,mul_le_mul_of_nonneg_left o (pow_pos p 4).le]

#print axioms passage_dose
#print axioms passage_step
end
end GlobalEnvZ.Crossing.Net.SlowCore
