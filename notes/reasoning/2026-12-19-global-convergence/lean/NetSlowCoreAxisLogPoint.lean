import NetSlowCoreAxisLogBarrier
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



def logCut (P c L δ : ℝ) :=
  Real.exp ((16*P*Real.log δ - 12*P*Real.log (1+(16*P*L+L)/c))/c-1)

theorem barrier_point {δ : ℝ} (pp : 0 < P) (pc : 0 < c) (pd : 0 < δ)
    {p f : Fin 4 → ℝ} (pn : ∀ i, c ≤ p i) (pf : ∀ i, 0 < f i) (fu : ∀ i, f i ≤ 1)
    (bd : logBarrier P D p f ≤ 12*P*Real.log (1+(16*P*L+L)/c))
    (i : Fin 4) (sm : f i ≤ logCut P c L δ) : D < δ := by
  by_contra! bad
  have h := Real.log_le_log (pf i) sm
  unfold logCut at h
  rw [Real.log_exp] at h
  have r := (le_div_iff₀ pc).mp (show Real.log (f i)+1 ≤ _ from le_sub_iff_add_le.mp h)
  have ng (j) := Real.log_nonpos (pf j).le (fu j)
  have e : (∑ j, p j*Real.log (f j)) ≤ p i*Real.log (f i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    apply add_le_of_nonpos_right
    exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (pc.le.trans (pn j)) (ng j)
  unfold logBarrier at bd
  linarith only [e,r,bd,pc,mul_le_mul_of_nonpos_right (pn i) (ng i),
    mul_le_mul_of_nonneg_left (Real.log_le_log pd bad) pp.le]

#print axioms barrier_point

end
end GlobalEnvZ.Crossing.Net.SlowCore
