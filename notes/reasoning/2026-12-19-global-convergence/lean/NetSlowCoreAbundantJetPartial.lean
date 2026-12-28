import NetSlowCoreAbundantJetSlope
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


def usable (q : Fin 11 → ℝ) (i : Fin 6) : Prop :=
  i.val < 4 ∨ (i.val = 4 ∧ q 6 ≠ 0)

def PartialChain (q : Fin 11 → ℝ) (x : ℝ → Species) (X : Species → Vector) : Prop :=
  ∀ t (i : Fin 6), usable q i →
    HasDerivAt (fun s => X (x s) i.castSucc) (X (x t) i.succ) t

theorem PartialChain.extend (h : PartialChain q x X) (t : ℝ) :
    ∃ f : ℝ → Vector, f t = X (x t) ∧
    (∀ i : Fin 6, HasDerivAt (fun s => f s i.castSucc) (f t i.succ) t) ∧
    ∀ s (i : Fin 6), usable q i → f s i.castSucc = X (x s) i.castSucc := by
  classical
  let f : ℝ → Vector := fun s i => if hi : i.val < 6 then
    if usable q ⟨i.val,hi⟩ then X (x s) i else
      (s-t)*X (x t) (Fin.succ ⟨i.val,hi⟩)+X (x t) i
    else X (x t) i
  have e : f t = X (x t) := by
    ext i; unfold f; split_ifs <;> simp
  refine ⟨f,e,?_,?_⟩
  · intro i
    rw [e]
    by_cases a : usable q i
    · simpa only [f,Fin.val_castSucc,dite_eq_left i.isLt,Fin.eta,ite_eq_left a] using h t i a
    simpa only [f,Fin.val_castSucc,dite_eq_left i.isLt,Fin.eta,ite_eq_right a,one_mul,id_eq] using
      ((((hasDerivAt_id t).sub_const t).mul_const (X (x t) i.succ)).add_const (X (x t) i.castSucc))
  intro s i a
  simp only [f,Fin.val_castSucc,dite_eq_left i.isLt,Fin.eta,ite_eq_left a]

set_option maxHeartbeats 1000000 in
theorem PartialChain.derivative (h : PartialChain q x X) (p b : Vector)
    (hp : p 6 = 0) (hb : b 6 = 0) (low : q 6 = 0 → p 5 = 0 ∧ b 5 = 0) (t : ℝ) :
    HasDerivAt (fun s => value p b (X (x s))) (change p b (X (x t))) t := by
  obtain ⟨f,e,d,r⟩ := h.extend t
  have v := derivative_at p b f t d
  rw [e] at v
  suffices (fun s => value p b (f s)) = (fun s => value p b (X (x s))) by rwa [this] at v
  funext s
  have a := r s 0 (Or.inl (by decide))
  have c := r s 1 (Or.inl (by decide))
  have g := r s 2 (Or.inl (by decide))
  have j := r s 3 (Or.inl (by decide))
  by_cases z : q 6 = 0
  · simp only [value,form,hp,hb,(low z).1,(low z).2,zero_mul,mul_zero,add_zero,a,c,g,j]
  have k := r s 4 (Or.inr ⟨rfl,z⟩)
  simp only [value,form,hp,hb,zero_mul,mul_zero,add_zero,a,c,g,j,k]

end PhaseJet
#print axioms PhaseJet.PartialChain.derivative
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
