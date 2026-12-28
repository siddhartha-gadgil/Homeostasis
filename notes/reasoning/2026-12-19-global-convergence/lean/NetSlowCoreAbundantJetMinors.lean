import NetSlowCoreAbundantJetDenominator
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

def minor (p b : Vector) (i j : Fin 7) := p i*b j-p j*b i

def table (p b : Vector) : Fin 7 → Fin 11 → ℝ :=
  ![![0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0],
    ![minor p b 1 0,
      2*minor p b 2 0,
      minor p b 2 1+3*minor p b 3 0,
      2*minor p b 3 1+4*minor p b 4 0,
      minor p b 3 2+3*minor p b 4 1+5*minor p b 5 0,
      2*minor p b 4 2+4*minor p b 5 1+6*minor p b 6 0,
      minor p b 4 3+3*minor p b 5 2+5*minor p b 6 1,
      2*minor p b 5 3+4*minor p b 6 2,
      minor p b 5 4+3*minor p b 6 3,
      2*minor p b 6 4,
      minor p b 6 5],
    ![minor p b 2 1-minor p b 3 0,
      2*minor p b 3 1-4*minor p b 4 0,
      2*minor p b 3 2+2*minor p b 4 1-10*minor p b 5 0,
      4*minor p b 4 2-20*minor p b 6 0,
      3*minor p b 4 3+5*minor p b 5 2-5*minor p b 6 1,
      6*minor p b 5 3+4*minor p b 6 2,
      4*minor p b 5 4+8*minor p b 6 3,
      8*minor p b 6 4,
      5*minor p b 6 5,
      0,
      0],
    ![minor p b 3 2-minor p b 4 1+minor p b 5 0,
      2*minor p b 4 2-4*minor p b 5 1+6*minor p b 6 0,
      3*minor p b 4 3+minor p b 5 2-9*minor p b 6 1,
      6*minor p b 5 3-4*minor p b 6 2,
      6*minor p b 5 4+6*minor p b 6 3,
      12*minor p b 6 4,
      10*minor p b 6 5,
      0,
      0,
      0,
      0],
    ![minor p b 4 3-minor p b 5 2+minor p b 6 1,
      2*minor p b 5 3-4*minor p b 6 2,
      4*minor p b 5 4,
      8*minor p b 6 4,
      10*minor p b 6 5,
      0,
      0,
      0,
      0,
      0,
      0],
    ![minor p b 5 4-minor p b 6 3,
      2*minor p b 6 4,
      5*minor p b 6 5,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0],
    ![minor p b 6 5,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0] ]

set_option maxHeartbeats 5000000 in
theorem expansion (p b : Vector) (hb : b 6 = 0) (m : ℝ) (i : Fin 7) :
    diagonal (boost m p) (shift (boost m b)) i =
      ∑ j : Fin 11, table p b i j*m^j.val := by
  fin_cases i <;>
    simp [diagonal,boost,shift,hb,Fin.sum_univ_succ,table,minor] <;> ring

end GrowthTest
end PhaseJet
#print axioms PhaseJet.GrowthTest.expansion
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
