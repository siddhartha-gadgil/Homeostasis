import NetSlowCoreAbundantJetGlobal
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

namespace GrowthTest
variable {A B C D F N O m l k : ℝ}

def boost (m : ℝ) (p : Vector) : Vector :=
  ![p 0+1*m^1*p 1+1*m^2*p 2+1*m^3*p 3+1*m^4*p 4+1*m^5*p 5+1*m^6*p 6,
    p 1+2*m^1*p 2+3*m^2*p 3+4*m^3*p 4+5*m^4*p 5+6*m^5*p 6,
    p 2+3*m^1*p 3+6*m^2*p 4+10*m^3*p 5+15*m^4*p 6,
    p 3+4*m^1*p 4+10*m^2*p 5+20*m^3*p 6,
    p 4+5*m^1*p 5+15*m^2*p 6,
    p 5+6*m^1*p 6,
    p 6]

def baseZ (B C D F l k : ℝ) : Vector :=
  let G := D+F
  let H := B+C+G
  let R := B*G+C*F
  ![B*G,H+R*l,1+H*l+R*k,l+H*k,k,0,0]

def baseT (A B C D F l k : ℝ) : Vector :=
  let Z := baseZ B C D F l k
  let G := C+D+F
  ![Z 0+A*(G+C*F*l),Z 1+A*(1+G*l+C*F*k),Z 2+A*(l+G*k),Z 3+A*k,Z 4,0,0]

def numerator (B C D F N O l k : ℝ) : Vector :=
  let Z := baseZ B C D F l k
  let K := N+O
  ![0,K*Z 0,Z 0+K*Z 1,Z 1+K*Z 2,Z 2+K*Z 3,Z 3+K*Z 4,Z 4]

def denominator (A B C D F O l k : ℝ) : Vector :=
  let T := baseT A B C D F l k
  ![O*T 0+A*C*F,T 0+O*T 1,T 1+O*T 2,T 2+O*T 3,T 3+O*T 4,T 4,0]

set_option maxHeartbeats 4000000 in
theorem numerator_eq (q v : Fin 11 → ℝ) (w : Times q U V) :
    left q v U V = boost (q 9)
      (numerator (q 1) (q 2) (q 3) (q 4) (v 9) (q 10) (q 5) (U*V)) := by
  have e := w.add
  rw [← e]
  funext i
  fin_cases i <;> simp [left,A₁,Z₁,T₁,I₁,J,step,lin,shift,basis,boost,numerator,baseZ] <;> ring

end GrowthTest
end PhaseJet
#print axioms PhaseJet.GrowthTest.numerator_eq
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
