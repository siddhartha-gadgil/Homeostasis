import NetSlowCoreAbundantJetGraphRigid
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

theorem graph_exclude (pw : 1 ≤ P) (h : MovingLimit P L q x)
    (cond : q 0 ≤ 6*q 4 ∨ q 2 ≤ q 4 ∨ q 4 ≤ 2*q 3) : False := by
  have pl := Instant.lag_positive pw h
  have w := times h.rates
  obtain ⟨X,c,chain,g,top,low,link⟩ := graph_chain h.toLimitSystem pw pl w
  have r := graph_rows h.toLimitSystem w chain link
  have a := r.graph_sensor h.toLimitSystem pl w chain
  have b := r.graph_output h.toLimitSystem pl pw w chain g
  obtain ⟨φ,hφ,e⟩ := h.graph
  obtain ⟨pos,nn⟩ := graph_sign pw h.rates w cond
  let p := A₁ q (slow q) (fast q)
  let j := graphRight q (slow q) (fast q)
  let D := fun z => diss p j (X z)
  have cd : Continuous D := by unfold D diss evaluate; fun_prop
  have cp : Continuous (Instant.primitive φ) :=
    continuous_iff_continuousAt.mpr fun t => (Instant.prim_diff hφ t).continuousAt
  have cv : Continuous (graphEnergy q (slow q) (fast q) φ X) :=
    (continuous_const.mul (cp.comp (show Continuous splitCoord by unfold splitCoord; fun_prop))).sub
      (value_cont p j c)
  have eq := Ends.collapse h.box cv.continuousOn cd.continuousOn
    (fun z _ => (diss_bounds pos nn (X z)).1)
    (fun t => ⟨_,le_rfl,graph_energy_deriv h.toLimitSystem pl w hφ e chain a b t⟩)
    (fun y tr z => graph_rigid h pw r c a b tr (chain.fixed c top low tr
      (fun t => (diss_bounds pos nn (X (y t))).2 (z t))))
  obtain ⟨i,u⟩ := h.box.1
  simp [eq] at u

theorem graph_threshold (pw : 1 ≤ P) :
    ∃ A B : ℝ, ∀ u : AbundantTrial P, u.rates 0 ≤ 6*u.rates 4 →
      A*u.sensor ≤ u.regulator → B < u.rates 8*u.sensor → False := by
  by_contra! bad
  have esc : escapes P (fun u => u.rates 0 ≤ 6*u.rates 4) := by
    intro A B
    obtain ⟨u,h,g,r,_⟩ := bad A B
    exact ⟨u,h,g,r⟩
  obtain ⟨L,_,q,x,h,_,c⟩ := moving_obstruction pw esc
  apply graph_exclude pw h
  left
  have cl : IsClosed {r : Fin 11 → ℝ | r 0 ≤ 6*r 4} := isClosed_le (by fun_prop) (by fun_prop)
  exact closure_minimal (by rintro _ ⟨u,hu,rfl⟩; exact hu) cl c

end PhaseJet
#print axioms PhaseJet.graph_exclude
#print axioms PhaseJet.graph_threshold
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
