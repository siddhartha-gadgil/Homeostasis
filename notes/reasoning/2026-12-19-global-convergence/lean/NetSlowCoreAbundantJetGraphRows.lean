import NetSlowCoreAbundantJetGraphChain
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

namespace PhaseJet
variable {X : Species → Vector}

open Circuit
variable {U V : ℝ}


theorem graph_rows (h : LimitSystem P L q x) (w : Times q U V) (c : PartialChain q x X)
    (e : ∀ t, exitFlux q (x t) = q 9*X (x t) 0+X (x t) 1) :
    FilterRows q U V x X := by
  obtain ⟨dj,di,dt,_,_,_,_⟩ := supports w
  have j : Rep x X (J q) (fun t => exitFlux q (x t)) := by
    intro t
    simp [J,step,lin,basis,shift,e,evaluate]
  have i : Rep x X (I₁ q V) (fun t => enterFlux q U V (x t)) := by
    intro t
    obtain ⟨_,d,_,_,_,a⟩ := pooled_stages h.rates h.rows w.hv w.ord w.add w.mul t
    rw [I₁,j.partial_step c dj _ _ d]
    linarith only [a]
  have f : Rep x X (T₁ q U V) (fun t => q 4*x t 2) := by
    intro t
    obtain ⟨d,_,_,_,a,_⟩ := pooled_stages h.rates h.rows w.hv w.ord w.add w.mul t
    rw [T₁,i.partial_step c di _ _ d]
    linarith only [a]
  refine ⟨j,i,f,?_,?_⟩
  · intro t
    have d : HasDerivAt (fun s => x s 2) (q 2*x t 1-(q 3+q 4+q 9)*x t 2) t := h.rows t 1
    rw [Z₁,f.partial_step c dt _ _ (d.const_mul (q 4))]
    ring
  intro t
  rw [H₁,eval_lin,i t,j t]
  exact (pooled_stages h.rates h.rows w.hv w.ord w.add w.mul t).2.2.2.1.symm

theorem FilterRows.graph_sensor (r : FilterRows q U V x X) (h : LimitSystem P L q x) (pl : 0 < q 5)
    (w : Times q U V) (c : PartialChain q x X) :
    Rep x X (A₁ q U V) (fun s => factor q*x s 0) := by
  intro t
  have d : HasDerivAt (fun s => x s 1)
      (q 0*x t 0-(q 1+q 2+q 9)*x t 1+q 3*x t 2+exitFlux q (x t)) t :=
    by
      rw [exitFlux,ite_eq_right pl.ne']
      exact (Delay.linear_rows h pl t).2.1
  have dz := (supports w).2.2.2.1
  rw [A₁,eval_lin,r.z.partial_step c dz _ _ (d.const_mul (q 2*q 4)),eval_lin,r.t t,r.j t]
  unfold factor
  ring

theorem FilterRows.graph_output (r : FilterRows q U V x X) (h : LimitSystem P L q x) (pl : 0 < q 5)
    (pw : 1 ≤ P) (w : Times q U V) (c : PartialChain q x X) (e : ∀ z, X z 0 = lift q U V z) :
    Rep x X (Y₁ q U V) (fun s => factor q*x s 6) := by
  intro t
  have pd := (denom_pos pw h.rates).2
  have dr := (supports w).2.2.2.2.1
  rw [Y₁,eval_lin,eval_lin,Rep.basis x X t,r.j t,r.rest.partial_step c dr _ _ (graph_tail_deriv h pl w t)]
  dsimp only
  rw [e]
  unfold lift
  rw [mul_div_cancel₀ _ pd.ne']
  ring

end PhaseJet
#print axioms PhaseJet.FilterRows.graph_sensor
#print axioms PhaseJet.FilterRows.graph_output
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
