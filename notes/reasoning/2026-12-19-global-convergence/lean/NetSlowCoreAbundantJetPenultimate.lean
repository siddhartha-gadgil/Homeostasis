import NetSlowCoreAbundantJetSquares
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
theorem automatic7 (_a : 0 ≤ A) (_b : 0 ≤ B) (_c : 0 ≤ C) (_d : 0 ≤ D)
    (_f : 0 ≤ F) (_n : 0 ≤ N) (_o : 0 ≤ O) (_u : 0 ≤ U) (_v : 0 ≤ V) :
    let M := minor (numerator B C D F N O (U+V) (U*V))
      (denominator A B C D F O (U+V) (U*V))
    0 ≤ M 3 1-2*M 4 0 := by
  simp [-sub_nonneg,minor,numerator,denominator,baseT,baseZ]
  let S := C+D+F
  let R := C*F
  have r : 0 ≤ R := mul_nonneg _c _f
  have a : 0 ≤ S^2-4*R := by
    unfold S R
    linarith only [sq_nonneg (C-F),sq_nonneg D,mul_nonneg _d (add_nonneg _c _f)]
  apply le_trans (by positivity : 0 ≤
    A*((O-R*O*U*V)^2+R/2*(2-O*U-O*V)^2+(R*U-S*O*V/2)^2+
      (R*V-S*O*U/2)^2+R*O^2/2*(U-V)^2+(S^2-4*R)*(1+3/4*O^2*(U^2+V^2)))+A*N*O*(C*U-F*V)^2+
    A*B*C*((F*U-O*V)^2+(F*V-O*U)^2))
  apply sub_nonneg.mp
  unfold S R
  ring_nf
  positivity

end GrowthTest
end PhaseJet
#print axioms PhaseJet.GrowthTest.automatic7
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
