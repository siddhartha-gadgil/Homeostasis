import NetSlowCoreAbundantJetCoefficients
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

variable {B₁ B₂ : Vector} {F₁ F₂ : ℝ → ℝ}

theorem Rep.step_at (r : Rep x X B₁ F₁) (h : Chain x X) (z : B₁ 6 = 0) (a c : ℝ)
    (d : HasDerivAt F₁ b t) :
    evaluate (step a c B₁) (X (x t)) = a*F₁ t+c*b := by
  rw [r.advance h z a c t,← d.deriv]

structure FilterRows (q : Fin 11 → ℝ) (U V : ℝ) (x : ℝ → Species) (X : Species → Vector) : Prop where
  j : Rep x X (J q) (fun t => exitFlux q (x t))
  i : Rep x X (I₁ q V) (fun t => enterFlux q U V (x t))
  t : Rep x X (T₁ q U V) (fun t => q 4*x t 2)
  z : Rep x X (Z₁ q U V) (fun t => q 2*q 4*x t 1)
  pool : Rep x X (H₁ q U V) (fun t => donorPool (x t))

theorem filter_rows (h : System P L q v x) (w : Times q U V) (c : Chain x X)
    (e : ∀ t, exitFlux q (x t) = q 9*X (x t) 0+X (x t) 1) :
    FilterRows q U V x X := by
  obtain ⟨dj,di,dt,_,_,_,_⟩ := degrees q U V
  have j : Rep x X (J q) (fun t => exitFlux q (x t)) := by
    intro t
    simp [J,step,lin,basis,shift,e,evaluate]
  have i : Rep x X (I₁ q V) (fun t => enterFlux q U V (x t)) := by
    intro t
    obtain ⟨_,d,_,_,_,a⟩ := stages h w.hv w.ord w.add w.mul t
    rw [I₁,j.step_at c dj _ _ d]
    linarith only [a]
  have f : Rep x X (T₁ q U V) (fun t => q 4*x t 2) := by
    intro t
    obtain ⟨d,_,_,_,a,_⟩ := stages h w.hv w.ord w.add w.mul t
    rw [T₁,i.step_at c di _ _ d]
    linarith only [a]
  refine ⟨j,i,f,?_,?_⟩
  · intro t
    have d : HasDerivAt (fun s => x s 2) (q 2*x t 1-(q 3+q 4+q 9)*x t 2) t := h.rows t 1
    rw [Z₁,f.step_at c dt _ _ (d.const_mul (q 4))]
    ring
  intro t
  rw [H₁,eval_lin,i t,j t]
  exact (stages h w.hv w.ord w.add w.mul t).2.2.2.1.symm

end PhaseJet
#print axioms PhaseJet.filter_rows
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
