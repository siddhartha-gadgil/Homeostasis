import NetSlowCoreAbundantFiniteSignals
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


namespace FiniteBinding
variable {u : AbundantPath P} {v : Fin 11 → ℝ} {q : Fin 11 → ℝ} {f : Filter ℕ}
variable {p : ℕ → AbundantPath P}

namespace Circuit
variable {U V : ℝ}

variable (g : Gains q U V)

def netCost (v : Fin 11 → ℝ) (η : ℝ) (z : Species) :=
  ∑ i, capacity g i*cost η (signal g (v 0) (v 10) z i) (rate g v (v 10) z i)

theorem input_scale (st : ∀ i, poolDrive q (reference v) 0 i = 0) (z : Species) :
    input q (amount v z) = v 10*input q z := by
  have e := st 0
  simp [input,poolDrive,amount] at e ⊢
  linarith only [e]

theorem expense (h : System P L q v x) (w : Times q U V) (pw : 1 ≤ P)
    (st : ∀ i, poolDrive q (reference v) 0 i = 0) (η t : ℝ)
    (da : HasDerivAt (fun s => amount v (x s) 0) r t)
    (dd : HasDerivAt (fun s => input q (amount v (x s))) G t) :
    ∃ z ≤ supply η (amount v (x t) 0) r (input q (amount v (x t))) G,
      HasDerivAt (fun s => netCost g v η (x s)) z t := by
  obtain ⟨δ,pδ,low⟩ := h.adp_floor pw st
  have bound := propagate g h w pw (v 0) (v 10) (d := δ) low
  have pos (i) : 0 < signal g (v 0) (v 10) (x t) i :=
    pδ.trans_le (bound _ (subset_closure ⟨t,rfl⟩) i)
  have e : r = rate g v (v 10) (x t) 0 :=
    da.unique (signal_deriv g h w (v 0) (v 10) t 0)
  rw [e]
  apply capacity_network η (weights g) (capacity g) 0
    (fun i s => signal g (v 0) (v 10) (x s) i)
    (fun i s => rate g v (v 10) (x s) i)
    (fun s => input q (amount v (x s))) (nonnegative g h.rates (w.hv.trans w.ord) w.hv)
    pos (balance g) (signal_deriv g h w _ _ t) dd
  intro s i
  rw [input_scale st]
  exact flow g h w _ _ _ _

end Circuit
#print axioms Circuit.expense
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
