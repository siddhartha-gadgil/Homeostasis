import NetSlowCoreAbundantJetTranslate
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

set_option maxHeartbeats 5500000 in
theorem denominator_eq (q : Fin 11 → ℝ) (w : Times q U V) :
    Y₁ q U V = boost (q 9)
      (denominator (q 0) (q 1) (q 2) (q 3) (q 4) (q 10) (q 5) (U*V)) := by
  unfold Y₁ denom offset
  rw [← w.add]
  funext i
  fin_cases i <;>
    simp [tailVec,H₁,Z₁,T₁,I₁,J,step,lin,shift,basis,boost,denominator,baseT,baseZ,factor] <;>
    ring

def poly (A B C D F N O l k m : ℝ) :=
  diagonal (boost m (numerator B C D F N O l k))
    (shift (boost m (denominator A B C D F O l k)))

theorem eq (q v : Fin 11 → ℝ) (w : Times q U V) :
    coefficients q v U V =
      poly (q 0) (q 1) (q 2) (q 3) (q 4) (v 9) (q 10) (q 5) (q 5*q 6) (q 9) := by
  unfold coefficients right poly
  rw [numerator_eq q v w,denominator_eq q w,w.mul]

end GrowthTest
end PhaseJet
#print axioms PhaseJet.GrowthTest.eq
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
