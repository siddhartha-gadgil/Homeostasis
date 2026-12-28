import NetSlowCoreAbundantJetSupport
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


open GrowthTest

def graphEnergy (q : Fin 11 → ℝ) (U V : ℝ) (φ : ℝ → ℝ) (X : Species → Vector) (z : Species) :=
  -(factor q)^2*Instant.primitive φ (splitCoord z) -
    value (A₁ q U V) (graphRight q U V) (X z)

theorem graph_energy_deriv (h : LimitSystem P L q x) (pl : 0 < q 5) (w : Times q U V)
    {φ : ℝ → ℝ} (hp : φ ∈ splitFamily) (e : ∀ t, x t 0 = φ (splitCoord (x t)))
    (c : PartialChain q x X)
    (a : Rep x X (A₁ q U V) (fun s => factor q*x s 0))
    (y : Rep x X (Y₁ q U V) (fun s => factor q*x s 6)) (t : ℝ) :
    HasDerivAt (fun s => graphEnergy q U V φ X (x s))
      (diss (A₁ q U V) (graphRight q U V) (X (x t))) t := by
  obtain ⟨_,_,_,_,_,sd,lo⟩ := supports w
  have d := (Delay.linear_rows h pl t).2.2
  have b : Rep x X (difference q U V) (fun s => -factor q*splitCoord (x s)) := by
    intro s
    rw [difference,eval_lin,y s,a s]
    unfold splitCoord
    ring
  have g : evaluate (graphRight q U V) (X (x t)) = -factor q*Delay.splitRate q (x t) :=
    (b.partial_der c sd t).unique (d.const_mul _)
  have dv := c.derivative (A₁ q U V) (graphRight q U V) (degrees q U V).2.2.2.2.1
    sd.2.1 (fun z => ⟨lo z,sd.2.2 z⟩) t
  have dp := (Instant.prim_diff hp _).comp t d
  have idn := identity (A₁ q U V) (graphRight q U V) (X (x t))
  rw [a t,g] at idn
  convert ((dp.const_mul (-(factor q)^2)).sub dv) using 1
  all_goals try rfl
  rw [← e t]
  unfold diss
  linarith only [idn]

end PhaseJet
#print axioms PhaseJet.graph_energy_deriv
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
