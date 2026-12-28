import NetSlowCoreAbundantFiniteTest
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
abbrev Vector := Fin 7 → ℝ
variable {X : Species → Vector}

def form (p b : Vector) (Z : Fin 6 → Fin 6 → ℝ) :=
  (p 0*b 1+p 1*b 0)*(Z 0 0/2)+
  (p 0*b 2+p 2*b 0)*(Z 0 1)+
  (p 0*b 3+p 3*b 0)*(Z 0 2-Z 1 1/2)+
  (p 0*b 4+p 4*b 0)*(Z 0 3-Z 1 2)+
  (p 0*b 5+p 5*b 0)*(Z 0 4-Z 1 3+Z 2 2/2)+
  (p 0*b 6+p 6*b 0)*(Z 0 5-Z 1 4+Z 2 3)+
  (p 1*b 2+p 2*b 1)*(Z 1 1/2)+
  (p 1*b 3+p 3*b 1)*(Z 1 2)+
  (p 1*b 4+p 4*b 1)*(Z 1 3-Z 2 2/2)+
  (p 1*b 5+p 5*b 1)*(Z 1 4-Z 2 3)+
  (p 1*b 6+p 6*b 1)*(Z 1 5-Z 2 4+Z 3 3/2)+
  (p 2*b 3+p 3*b 2)*(Z 2 2/2)+
  (p 2*b 4+p 4*b 2)*(Z 2 3)+
  (p 2*b 5+p 5*b 2)*(Z 2 4-Z 3 3/2)+
  (p 2*b 6+p 6*b 2)*(Z 2 5-Z 3 4)+
  (p 3*b 4+p 4*b 3)*(Z 3 3/2)+
  (p 3*b 5+p 5*b 3)*(Z 3 4)+
  (p 3*b 6+p 6*b 3)*(Z 3 5-Z 4 4/2)+
  (p 4*b 5+p 5*b 4)*(Z 4 4/2)+
  (p 4*b 6+p 6*b 4)*(Z 4 5)+
  (p 5*b 6+p 6*b 5)*(Z 5 5/2)

def diagonal (p b : Vector) : Vector :=
  ![p 0*b 0,
    p 1*b 1-(p 0*b 2+p 2*b 0),
    p 2*b 2+(p 0*b 4+p 4*b 0)-(p 1*b 3+p 3*b 1),
    p 3*b 3-(p 0*b 6+p 6*b 0)+(p 1*b 5+p 5*b 1)-(p 2*b 4+p 4*b 2),
    p 4*b 4+(p 2*b 6+p 6*b 2)-(p 3*b 5+p 5*b 3),
    p 5*b 5-(p 4*b 6+p 6*b 4),
    p 6*b 6]

def evaluate (p u : Vector) := p 0*u 0+p 1*u 1+p 2*u 2+p 3*u 3+p 4*u 4+p 5*u 5+p 6*u 6

def value (p b u : Vector) := form p b (fun i j => u i.castSucc*u j.castSucc)
def change (p b u : Vector) :=
  form p b (fun i j => u i.succ*u j.castSucc+u i.castSucc*u j.succ)

set_option maxHeartbeats 4000000 in
theorem identity (p b u : Vector) :
    evaluate p u*evaluate b u = change p b u+evaluate (diagonal p b) (fun i => (u i)^2) := by
  simp [evaluate,change,form,diagonal,Fin.castSucc,Fin.succ]
  ring

end PhaseJet
#print axioms PhaseJet.identity
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
