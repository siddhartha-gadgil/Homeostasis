import NetSlowCoreAbundantJetExitFast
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


set_option maxRecDepth 6000

set_option maxHeartbeats 11000000 in
theorem cross_low (_b : 0 ≤ B) (_c : 0 ≤ C) (_d : 0 ≤ D) (_f : 0 ≤ F) (_o : 0 ≤ O) (_u : 0 ≤ U) (_v : 0 ≤ V) :
    0 ≤ single (0*F) B (C+F) D F (1*F) (O+B+(C+F)) ((U+V)+V) ((U+V)*V) +
      single (3*F) B (C+F) D F (0*F) (O+B+(C+F)) ((U+V)+V) ((U+V)*V) := by
  simp [-sub_nonneg,single,numerator,denominator,baseT,baseZ]
  ring_nf
  positivity

set_option maxHeartbeats 11000000 in
theorem cross_high (_b : 0 ≤ B) (_c : 0 ≤ C) (_d : 0 ≤ D) (_f : 0 ≤ F) (_o : 0 ≤ O) (_u : 0 ≤ U) (_v : 0 ≤ V) :
    0 ≤ single (3*F) B (C+F) D F (2*F) (O+B+(C+F)) ((U+V)+V) ((U+V)*V) +
      single (6*F) B (C+F) D F (1*F) (O+B+(C+F)) ((U+V)+V) ((U+V)*V) := by
  simp [-sub_nonneg,single,numerator,denominator,baseT,baseZ]
  ring_nf
  positivity

end GrowthTest
end PhaseJet
#print axioms PhaseJet.GrowthTest.cross_low
#print axioms PhaseJet.GrowthTest.cross_high
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
