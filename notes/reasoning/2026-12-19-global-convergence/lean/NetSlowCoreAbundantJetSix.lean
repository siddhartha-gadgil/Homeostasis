import NetSlowCoreAbundantJetMiddle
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

def six (M : Fin 7 → Fin 7 → ℝ) :=
  0 ≤ M 2 1-M 3 0 ∧
  0 ≤ M 3 1-2*M 4 0 ∧
  0 ≤ M 3 2+M 4 1-5*M 5 0 ∧
  0 ≤ M 3 2-M 4 1+M 5 0 ∧
  0 ≤ M 4 2-2*M 5 1+3*M 6 0 ∧
  0 ≤ M 4 3-M 5 2+M 6 1

set_option maxHeartbeats 3400000 in
theorem suffice {p b : Vector} (z : ∀ i, 0 ≤ minor p b i 0) (e : ∀ j, 0 ≤ minor p b 6 j)
    (h0 : 0 ≤ minor p b 4 1)
    (h1 : 0 ≤ minor p b 5 1)
    (h2 : 0 ≤ minor p b 5 2-3*minor p b 6 1)
    (h3 : 0 ≤ minor p b 5 3-2*minor p b 6 2)
    (h4 : 0 ≤ minor p b 5 4-minor p b 6 3)
    (h5 : 0 ≤ minor p b 4 2-5*minor p b 6 0)
    (cond : six (minor p b)) (i : Fin 7) (j : Fin 11) : 0 ≤ table p b i j := by
  obtain ⟨h6,h7,h8,h9,h10,h11⟩ := cond
  fin_cases i <;> fin_cases j <;> simp [table] <;>
    linarith only [z 1,z 2,z 3,z 4,z 5,z 6,e 1,e 2,e 3,e 4,e 5,
      h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]

theorem edge (a : 0 ≤ A) (b : 0 ≤ B) (c : 0 ≤ C) (d : 0 ≤ D)
    (f : 0 ≤ F) (n : 0 ≤ N) (o : 0 ≤ O) (pl : 0 ≤ l) (pk : 0 ≤ k) :
    let M := minor (numerator B C D F N O l k) (denominator A B C D F O l k)
    (∀ i, 0 ≤ M i 0) ∧ ∀ j, 0 ≤ M 6 j := by
  intro M
  constructor <;> intro i <;> fin_cases i <;>
    simp [M,minor,numerator,denominator,baseT,baseZ] <;> positivity

theorem reduce (a : 0 ≤ A) (b : 0 ≤ B) (c : 0 ≤ C) (d : 0 ≤ D)
    (f : 0 ≤ F) (n : 0 ≤ N) (o : 0 ≤ O) (u : 0 ≤ U) (v : 0 ≤ V)
    (cond : six (minor (numerator B C D F N O (U+V) (U*V))
      (denominator A B C D F O (U+V) (U*V)))) :
    check A B C D F N O (U+V) (U*V) := by
  obtain ⟨z,e⟩ := edge a b c d f n o (add_nonneg u v) (mul_nonneg u v)
  exact suffice z e (automatic0 a b c d f n o u v)
    (automatic1 a b c d f n o u v)
    (automatic2 a b c d f n o u v)
    (automatic3 a b c d f n o u v)
    (automatic4 a b c d f n o u v)
    (automatic5 a b c d f n o u v) cond

end GrowthTest
end PhaseJet
#print axioms PhaseJet.GrowthTest.reduce
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
