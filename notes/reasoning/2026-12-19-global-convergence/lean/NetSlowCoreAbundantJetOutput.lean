import NetSlowCoreAbundantJetFilter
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

theorem FilterRows.sensor (r : FilterRows q U V x X) (h : System P L q v x)
    (w : Times q U V) (c : Chain x X) :
    Rep x X (A₁ q U V) (fun s => factor q*x s 0) := by
  intro t
  have d : HasDerivAt (fun s => x s 1)
      (q 0*x t 0-(q 1+q 2+q 9)*x t 1+q 3*x t 2+exitFlux q (x t)) t :=
    (Circuit.read_deriv h w t).2 1
  have dz := (degrees q U V).2.2.2.1
  rw [A₁,eval_lin,r.z.step_at c dz _ _ (d.const_mul (q 2*q 4)),eval_lin,r.t t,r.j t]
  unfold factor
  ring

theorem FilterRows.rest (r : FilterRows q U V x X) :
    Rep x X (tailVec q U V) (fun s => tail q U V (x s)) := by
  intro t
  simp only [tailVec,eval_lin,r.z t,r.t t,r.pool t,r.j t,tail,remainder]
  ring

theorem FilterRows.output (r : FilterRows q U V x X) (h : System P L q v x)
    (pw : 1 ≤ P) (w : Times q U V) (c : Chain x X) (e : ∀ z, X z 0 = lift q U V z) :
    Rep x X (Y₁ q U V) (fun s => factor q*x s 6) := by
  intro t
  have pd := (denom_pos pw h.rates).2
  have dr := (degrees q U V).2.2.2.2.2.1
  rw [Y₁,eval_lin,eval_lin,Rep.basis x X t,r.j t,r.rest.step_at c dr _ _ (tail_deriv h w t)]
  dsimp only
  rw [e]
  unfold lift
  rw [mul_div_cancel₀ _ pd.ne']
  ring

end PhaseJet
#print axioms PhaseJet.FilterRows.sensor
#print axioms PhaseJet.FilterRows.output
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
