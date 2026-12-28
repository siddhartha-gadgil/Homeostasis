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
theorem shift_capture (_a : 0 ≤ A) (_b : 0 ≤ B) (_c : 0 ≤ C) (_d : 0 ≤ D) (_f : 0 ≤ F) (_o : 0 ≤ O) (_u : 0 ≤ U) (_v : 0 ≤ V) :
    0 ≤ single (A+(O+B+C)) B C D (C+F) ((A+(O+B+C))/3) (O+B+C) ((U+V)+V) ((U+V)*V) := by
  apply le_trans (by positivity : 0 ≤ (A+(O+B+C))*B*C*(O+B+C)*((1-(C+F)*(U+V))^2+(1-(C+F)*V)^2)/2 + C^2*((A*(C+F)*(U+2*V)/2-(C+2*F)/3)^2+(A-F/3)^2))
  apply sub_nonneg.mp
  simp [-sub_nonneg,single,numerator,denominator,baseT,baseZ]
  ring_nf
  positivity

end GrowthTest
end PhaseJet
#print axioms PhaseJet.GrowthTest.shift_capture
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
