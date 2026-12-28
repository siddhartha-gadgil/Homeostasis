import NetSlowCoreAbundantJetGraphGlobal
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
theorem zero_capture (_a : 0 ≤ A) (_b : 0 ≤ B) (_c : 0 ≤ C) (_d : 0 ≤ D) (_f : 0 ≤ F) (_n : 0 ≤ N) (_u : 0 ≤ U) (_v : 0 ≤ V) :
    0 ≤ single A B C D (C+F) (N+B+C) 0 ((U+V)+V) ((U+V)*V) := by
  simp [-sub_nonneg,single,numerator,denominator,baseT,baseZ]
  ring_nf
  positivity

set_option maxHeartbeats 11000000 in
theorem zero_release (_a : 0 ≤ A) (_b : 0 ≤ B) (_c : 0 ≤ C) (_d : 0 ≤ D) (_f : 0 ≤ F) (_n : 0 ≤ N) (_u : 0 ≤ U) (_v : 0 ≤ V) :
    0 ≤ single A B C (D+F/2) F (N+B+C) 0 ((U+V)+V) ((U+V)*V) := by
  simp [-sub_nonneg,single,numerator,denominator,baseT,baseZ]
  ring_nf
  positivity

set_option maxHeartbeats 11000000 in
theorem zero_fast (_b : 0 ≤ B) (_c : 0 ≤ C) (_d : 0 ≤ D) (_f : 0 ≤ F) (_n : 0 ≤ N) (_u : 0 ≤ U) (_v : 0 ≤ V) :
    0 ≤ single (6*F) B (C+F) D F (N+B+(C+F)) 0 ((U+V)+V) ((U+V)*V) := by
  simp [-sub_nonneg,single,numerator,denominator,baseT,baseZ]
  ring_nf
  positivity

end GrowthTest
end PhaseJet
#print axioms PhaseJet.GrowthTest.zero_capture
#print axioms PhaseJet.GrowthTest.zero_release
#print axioms PhaseJet.GrowthTest.zero_fast
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
