import NetSlowCoreAbundantJetBasis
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

variable (q v : Fin 11 → ℝ) (U V : ℝ)

def J := step (q 9) 1 basis
def I₁ := step (1+q 9*V) V (J q)
def T₁ := step (1+q 9*U) U (I₁ q V)
def Z₁ := step (q 3+q 4+q 9) 1 (T₁ q U V)
def A₁ := lin 1 (step (q 1+q 2+q 9) 1 (Z₁ q U V)) (-1)
  (lin (q 2*q 3) (T₁ q U V) (q 2*q 4) (J q))
def H₁ := lin U (I₁ q V) V (J q)
def tailVec := lin 1 (Z₁ q U V) 1
  (lin (q 1+q 2+q 0) (lin 1 (T₁ q U V) (q 3+q 4) (H₁ q U V)) 1
    (lin (q 2*(q 0-q 3)) (H₁ q U V) (factor q*U*V) (J q)))
def Y₁ := lin 1 (lin (denom q) basis (offset q) (J q)) 1
  (step (q 10+q 9) 1 (tailVec q U V))
def left (q v : Fin 11 → ℝ) (U V : ℝ) := step (v 9+q 10+q 9) 1 (A₁ q U V)
def right := shift (Y₁ q U V)

theorem degrees : J q 6 = 0 ∧ I₁ q V 6 = 0 ∧ T₁ q U V 6 = 0 ∧ Z₁ q U V 6 = 0 ∧
    A₁ q U V 6 = 0 ∧ tailVec q U V 6 = 0 ∧ Y₁ q U V 6 = 0 := by
  simp [Y₁,tailVec,H₁,A₁,Z₁,T₁,I₁,J,basis,step,lin,shift]

end PhaseJet
#print axioms PhaseJet.degrees
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
