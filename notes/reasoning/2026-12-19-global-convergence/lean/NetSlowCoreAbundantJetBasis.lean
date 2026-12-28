import NetSlowCoreAbundantJetLift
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

def basis : Vector := ![1,0,0,0,0,0,0]
def shift (b : Vector) : Vector := ![0,b 0,b 1,b 2,b 3,b 4,b 5]
def lin (a : ℝ) (b : Vector) (c : ℝ) (d : Vector) : Vector := fun i => a*b i+c*d i
def step (a c : ℝ) (b : Vector) := lin a b c (shift b)

def Rep (x : ℝ → Species) (X : Species → Vector) (b : Vector) (f : ℝ → ℝ) : Prop :=
  ∀ t, evaluate b (X (x t)) = f t

theorem Rep.basis (x : ℝ → Species) (X : Species → Vector) :
    Rep x X PhaseJet.basis (fun t => X (x t) 0) := by
  intro t
  simp [evaluate,PhaseJet.basis]

theorem eval_lin (a c : ℝ) (b d u : Vector) :
    evaluate (lin a b c d) u = a*evaluate b u+c*evaluate d u := by
  unfold evaluate lin
  ring

theorem Rep.der (r : Rep x X B₁ F₁) (h : Chain x X) (z : B₁ 6 = 0) (t : ℝ) :
    HasDerivAt F₁ (evaluate (shift B₁) (X (x t))) t := by
  rw [← show (fun s => evaluate B₁ (X (x s))) = F₁ from funext r]
  have a (i : Fin 6) := (h t i).const_mul (B₁ i.castSucc)
  have g := (((((a 0).add (a 1)).add (a 2)).add (a 3)).add (a 4)).add (a 5)
  convert g using 1
  · funext s; simp [evaluate,z,Fin.castSucc]
  simp [evaluate,shift,Fin.castSucc,Fin.succ]

theorem Rep.combine (r : Rep x X B₁ F₁) (s : Rep x X B₂ F₂) (a b : ℝ) :
    Rep x X (lin a B₁ b B₂) (fun t => a*F₁ t+b*F₂ t) := by
  intro t
  rw [eval_lin,r t,s t]

theorem Rep.advance (r : Rep x X B₁ F₁) (h : Chain x X) (z : B₁ 6 = 0) (a c : ℝ) :
    Rep x X (step a c B₁) (fun t => a*F₁ t+c*deriv F₁ t) := by
  intro t
  rw [step,eval_lin,r t,← (r.der h z t).deriv]

end PhaseJet
#print axioms PhaseJet.Rep.advance
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
