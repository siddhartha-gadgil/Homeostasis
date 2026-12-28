import NetSlowCoreAbundantJetPenultimate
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

def single (A B C D F N O l k : ℝ) :=
  let p := numerator B C D F N O l k
  let b := denominator A B C D F O l k
  p 2*b 1-p 1*b 2-p 3*b 0

theorem check_iff (a : 0 ≤ A) (b : 0 ≤ B) (c : 0 ≤ C) (d : 0 ≤ D)
    (f : 0 ≤ F) (n : 0 ≤ N) (o : 0 ≤ O) (u : 0 ≤ U) (v : 0 ≤ V) :
    check A B C D F N O (U+V) (U*V) ↔ 0 ≤ single A B C D F N O (U+V) (U*V) := by
  let p := numerator B C D F N O (U+V) (U*V)
  let y := denominator A B C D F O (U+V) (U*V)
  have e : single A B C D F N O (U+V) (U*V) = minor p y 2 1-minor p y 3 0 := by
    change p 2*y 1-p 1*y 2-p 3*y 0 = _
    have z : p 0 = 0 := rfl
    simp [minor,z]
  rw [e]
  constructor
  · intro h
    exact h 2 0
  intro h
  exact reduce a b c d f n o u v ⟨h,automatic7 a b c d f n o u v,
    automatic8 a b c d f n o u v,
    automatic9 a b c d f n o u v,
    automatic10 a b c d f n o u v,
    automatic11 a b c d f n o u v⟩

end GrowthTest
end PhaseJet
#print axioms PhaseJet.GrowthTest.check_iff
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
