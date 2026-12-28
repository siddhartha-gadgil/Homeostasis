import NetSlowCoreAxisPulseRate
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



def chainEdge (i j : Fin 4) : Prop :=
  i.val+1 = j.val ∨ j.val+1 = i.val

theorem chain_path (f : Fin 4 → ℝ) (h : ∀ i j, chainEdge i j → f i-f j ≤ L)
    (i j : Fin 4) : f i-f j ≤ 3*L := by
  have a := h 0 1 (by unfold chainEdge; decide)
  have b := h 1 0 (by unfold chainEdge; decide)
  have c := h 1 2 (by unfold chainEdge; decide)
  have d := h 2 1 (by unfold chainEdge; decide)
  have e := h 2 3 (by unfold chainEdge; decide)
  have g := h 3 2 (by unfold chainEdge; decide)
  fin_cases i <;> fin_cases j <;> norm_num <;> linarith

theorem chain_log (f : Fin 4 → ℝ) (pf : ∀ i, 0 < f i) (pd : 0 < D)
    (h : ∀ i j, chainEdge i j → D*(f i/f j) ≤ C)
    (top : ∃ j, D ≤ f j) (i : Fin 4) : 4*Real.log D-Real.log (f i) ≤ 3*Real.log C := by
  obtain ⟨j,hj⟩ := top
  have edge (a b) (e : chainEdge a b) :
      Real.log (f a)-Real.log (f b) ≤ Real.log C-Real.log D := by
    have r := Real.log_le_log (mul_pos pd (div_pos (pf a) (pf b))) (h a b e)
    rw [Real.log_mul pd.ne' (div_pos (pf a) (pf b)).ne',
      Real.log_div (pf a).ne' (pf b).ne'] at r
    linarith only [r]
  linarith only [chain_path (fun l => Real.log (f l)) edge j i, Real.log_le_log pd hj]

#print axioms chain_log

end
end GlobalEnvZ.Crossing.Net.SlowCore
