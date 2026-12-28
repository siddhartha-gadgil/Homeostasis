import NetSlowCoreAbundantJetExitCross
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

variable {K T : ℝ}

set_option maxHeartbeats 6000000 in
theorem blend {a b r : ℝ} (hr : 0 ≤ r) (lr : r ≤ 1)
    (x : 0 ≤ single a B C D F (a/3) O l k)
    (y : 0 ≤ single b B C D F (b/3) O l k)
    (z : 0 ≤ single a B C D F (b/3) O l k + single b B C D F (a/3) O l k) :
    0 ≤ single ((1-r)*a+r*b) B C D F (((1-r)*a+r*b)/3) O l k := by
  have eq : single ((1-r)*a+r*b) B C D F (((1-r)*a+r*b)/3) O l k =
      (1-r)^2*single a B C D F (a/3) O l k + r^2*single b B C D F (b/3) O l k +
      (1-r)*r*(single a B C D F (b/3) O l k + single b B C D F (a/3) O l k) := by
    simp [single,numerator,denominator,baseT]
    ring
  rw [eq]
  exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) x) (mul_nonneg (sq_nonneg _) y))
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr lr) hr) z)

set_option maxHeartbeats 4000000 in
theorem exit_mix (n : 0 ≤ N) (o : 0 < O)
    (x : 0 ≤ single A B C D F (N+O+T) 0 l k)
    (y : 0 ≤ single A B C D F T (N+O) l k) :
    0 ≤ single A B C D F (N+T) O l k := by
  have eq : (N+O)*single A B C D F (N+T) O l k =
      N*single A B C D F (N+O+T) 0 l k + O*single A B C D F T (N+O) l k := by
    simp [single,numerator,denominator]
    ring
  exact nonneg_of_mul_nonneg_right ((add_nonneg (mul_nonneg n x) (mul_nonneg o.le y)).trans eq.ge)
    (add_pos_of_nonneg_of_pos n o)

end GrowthTest
end PhaseJet
#print axioms PhaseJet.GrowthTest.blend
#print axioms PhaseJet.GrowthTest.exit_mix
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
