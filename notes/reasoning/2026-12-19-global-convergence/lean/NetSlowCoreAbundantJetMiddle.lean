import NetSlowCoreAbundantJetTop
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

set_option maxRecDepth 5000

set_option maxHeartbeats 5000000 in
theorem automatic0 (_a : 0 ≤ A) (_b : 0 ≤ B) (_c : 0 ≤ C) (_d : 0 ≤ D)
    (_f : 0 ≤ F) (_n : 0 ≤ N) (_o : 0 ≤ O) (_u : 0 ≤ U) (_v : 0 ≤ V) :
    let M := minor (numerator B C D F N O (U+V) (U*V))
      (denominator A B C D F O (U+V) (U*V))
    0 ≤ M 4 1 := by
  simp [-sub_nonneg,minor,numerator,denominator,baseT,baseZ]
  ring_nf
  positivity

set_option maxHeartbeats 5000000 in
theorem automatic5 (_a : 0 ≤ A) (_b : 0 ≤ B) (_c : 0 ≤ C) (_d : 0 ≤ D)
    (_f : 0 ≤ F) (_n : 0 ≤ N) (_o : 0 ≤ O) (_u : 0 ≤ U) (_v : 0 ≤ V) :
    let M := minor (numerator B C D F N O (U+V) (U*V))
      (denominator A B C D F O (U+V) (U*V))
    0 ≤ M 4 2-5*M 6 0 := by
  simp [-sub_nonneg,minor,numerator,denominator,baseT,baseZ]
  ring_nf
  positivity

end GrowthTest
end PhaseJet
#print axioms PhaseJet.GrowthTest.automatic0
#print axioms PhaseJet.GrowthTest.automatic5
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
