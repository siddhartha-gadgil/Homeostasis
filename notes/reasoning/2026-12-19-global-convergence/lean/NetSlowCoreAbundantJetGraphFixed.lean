import NetSlowCoreAbundantJetGraphRows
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

variable {y : ℝ → Species}

theorem PartialChain.fixed (c : Continuous X) (h : PartialChain q x X)
    (top : ∀ z, X z 6 = 0) (low : q 6 = 0 → ∀ z, X z 5 = 0)
    (tr : Translate x y) (z : ∀ t, X (y t) 1 = 0) (s : ℝ) : X (y s) = X (y 0) := by
  have d (i : Fin 6) (u : usable q i) (t) := tr.rows
    (fun w => X w i.castSucc) (fun w => X w i.succ) (by fun_prop) (by fun_prop)
    (fun r => h r i u) t
  have step₀ (i : Fin 6) (u : usable q i) (a : ∀ t, X (y t) i.castSucc = 0)
      (t) : X (y t) i.succ = 0 := by
    have e := d i u t
    rw [show (fun r => X (y r) i.castSucc) = (fun _ => 0) from funext a] at e
    exact e.unique (hasDerivAt_const _ _)
  have z₂ : ∀ t, X (y t) 2 = 0 := step₀ 1 (Or.inl (by decide)) z
  have z₃ : ∀ t, X (y t) 3 = 0 := step₀ 2 (Or.inl (by decide)) z₂
  have z₄ : ∀ t, X (y t) 4 = 0 := step₀ 3 (Or.inl (by decide)) z₃
  have z₅ : ∀ t, X (y t) 5 = 0 := by
    by_cases e : q 6 = 0
    · exact fun t => low e _
    exact step₀ 4 (Or.inr ⟨rfl,e⟩) z₄
  have r (t) : HasDerivAt (fun b => X (y b) 0) 0 t := by
    rw [← z t]
    exact d 0 (Or.inl (by decide)) t
  have a : X (y s) 0 = X (y 0) 0 :=
    is_const_of_deriv_eq_zero (fun t => (r t).differentiableAt) (fun t => (r t).deriv) s 0
  ext i
  fin_cases i <;> simp [a,z,z₂,z₃,z₄,z₅,top]

theorem Rep.fixed {b : Vector} {F : Species → ℝ} (r : Rep x X b (fun t => F (x t)))
    (c : Continuous X) (cf : Continuous F) (tr : Translate x y)
    (eq : ∀ s, X (y s) = X (y 0)) (s : ℝ) : F (y s) = F (y 0) := by
  have a (t) := hull_eq (a := fun w => evaluate b (X w))
    (by unfold evaluate; fun_prop) cf r (tr.mem t)
  rw [← a s,← a 0,eq s]

end PhaseJet
#print axioms PhaseJet.PartialChain.fixed
#print axioms PhaseJet.Rep.fixed
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
