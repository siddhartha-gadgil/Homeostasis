import NetSlowCoreAbundantJetPartial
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


def Supported (q : Fin 11 → ℝ) (b : Vector) :=
  b 6 = 0 ∧ b 5 = 0 ∧ (q 6 = 0 → b 4 = 0)

theorem Rep.partial_der {B₁ : Vector} {F₁ : ℝ → ℝ} (r : Rep x X B₁ F₁)
    (h : PartialChain q x X) (z : Supported q B₁) (t : ℝ) :
    HasDerivAt F₁ (evaluate (shift B₁) (X (x t))) t := by
  rw [← show (fun s => evaluate B₁ (X (x s))) = F₁ from funext r]
  have a (i : Fin 6) : HasDerivAt (fun s => B₁ i.castSucc*X (x s) i.castSucc)
      (B₁ i.castSucc*X (x t) i.succ) t := by
    by_cases u : usable q i
    · exact (h t i u).const_mul _
    have e : B₁ i.castSucc = 0 := by
      fin_cases i
      · exact False.elim (u (Or.inl (by decide)))
      · exact False.elim (u (Or.inl (by decide)))
      · exact False.elim (u (Or.inl (by decide)))
      · exact False.elim (u (Or.inl (by decide)))
      · exact z.2.2 (by by_contra ne; exact u (Or.inr ⟨rfl,ne⟩))
      exact z.2.1
    simp only [e,zero_mul]
    exact hasDerivAt_const _ _
  have g := (((((a 0).add (a 1)).add (a 2)).add (a 3)).add (a 4)).add (a 5)
  convert g using 1
  · funext s; simp [evaluate,z.1,Fin.castSucc]
  simp [evaluate,shift,Fin.castSucc,Fin.succ]

theorem Rep.partial_step {B₁ : Vector} {F₁ : ℝ → ℝ} (r : Rep x X B₁ F₁)
    (h : PartialChain q x X) (z : Supported q B₁) (a c : ℝ)
    (d : HasDerivAt F₁ b t) :
    evaluate (step a c B₁) (X (x t)) = a*F₁ t+c*b := by
  rw [step,eval_lin,r t,(r.partial_der h z t).unique d]

def difference (q : Fin 11 → ℝ) (U V : ℝ) := lin 1 (Y₁ q U V) (-1) (A₁ q U V)

set_option maxHeartbeats 2000000 in
theorem supports (w : Times q U V) :
    Supported q (J q) ∧ Supported q (I₁ q V) ∧ Supported q (T₁ q U V) ∧
    Supported q (Z₁ q U V) ∧ Supported q (tailVec q U V) ∧
    Supported q (difference q U V) ∧ (q 6 = 0 → A₁ q U V 5 = 0) := by
  have e (z : q 6 = 0) : V = 0 := by
    have k := w.mul
    rw [z,mul_zero] at k
    rcases mul_eq_zero.mp k with u|v
    · exact le_antisymm (w.ord.trans u.le) w.hv
    exact v
  simp [Supported,difference,Y₁,tailVec,H₁,A₁,Z₁,T₁,I₁,J,basis,step,lin,shift]
  repeat' apply And.intro
  all_goals intro z; simp [e z]

end PhaseJet
#print axioms PhaseJet.Rep.partial_der
#print axioms PhaseJet.supports
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
