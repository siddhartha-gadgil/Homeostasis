import NetSlowCoreAbundantJetSingle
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

def score (k : Nine.Rates) (R : ℝ) :=
  single (k 0) (k 1) (k 2) (k 3) (k 4) (k 9) (k 10)
    (transferLag k R) (transferLag k R*transferTime k R)

theorem scalar_iff (hk : ∀ i, 0 < k i) (hr : 0 < R) :
    rateCheck k R ↔ 0 ≤ score k R := by
  obtain ⟨_,w⟩ := actual_times hk hr 0
  have a := check_iff (hk 0).le (hk 1).le (hk 2).le (hk 3).le
    (hk 4).le (hk 9).le (hk 10).le (w.hv.trans w.ord) w.hv
  rw [w.add,w.mul] at a
  exact a

theorem scalar_global (pw : 1 ≤ P) (B : ℝ) :
    ∃ H > 0, ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k P →
      k 0 ≤ P → k 1 ≤ P → k 2 ≤ P → k 3 ≤ P → k 9 ≤ P → k 10 ≤ P →
      0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
      H*E ≤ R → (k 8*E ≤ B ∨ 3*(k 2*k 4) ≤ 2*(k 3+k 4)*(k 2+(k 3+k 4))) →
      0 ≤ score k R → Cut.ClassGlobal k m E R := by
  obtain ⟨H,ph,g⟩ := uniform_global pw B
  refine ⟨H,ph,?_⟩
  intro k m E R hk win a b c d n o he hr hm hy big cond pass
  exact g hk win a b c d n o he hr hm hy big cond ((scalar_iff hk hr).mpr pass)

end GrowthTest
end PhaseJet
#print axioms PhaseJet.GrowthTest.scalar_iff
#print axioms PhaseJet.GrowthTest.scalar_global
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
