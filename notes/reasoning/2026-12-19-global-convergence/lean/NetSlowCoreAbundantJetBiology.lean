import NetSlowCoreAbundantJetRegimes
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

def comparisons (k : Nine.Rates) : Prop :=
  (k 0 ≤ k 10 ∧ k 4 ≤ k 10 ∧ (k 0 ≤ k 4 ∨ k 2 ≤ k 4 ∨ k 4 ≤ 2*k 3)) ∨
  (k 4+k 10 ≤ k 9 ∧ (k 0 ≤ 6*k 4 ∨ k 2 ≤ k 4 ∨ k 4 ≤ 2*k 3))

theorem score_nonneg (hk : ∀ i, 0 < k i) (hr : 0 < R) (reg : comparisons k) :
    0 ≤ score k R := by
  obtain ⟨_,w⟩ := actual_times hk hr 0
  have run : ∀ U V : ℝ, 0 ≤ V → V ≤ U →
      0 ≤ single (k 0) (k 1) (k 2) (k 3) (k 4) (k 9) (k 10) (U+V) (U*V) := by
    intro U V v l
    rcases reg with ⟨a,f,cond⟩|⟨n,cond⟩
    · exact catalytic (hk 0) (hk 1).le (hk 2).le (hk 3).le (hk 4).le (hk 9).le v l a f cond
    exact dissociation (hk 0) (hk 1).le (hk 2).le (hk 3).le (hk 4).le (hk 10).le v l n cond
  have e := run _ _ w.hv w.ord
  rw [w.add,w.mul] at e
  exact e

theorem comparison_global (pw : 1 ≤ P) (B : ℝ) :
    ∃ H > 0, ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k P →
      k 0 ≤ P → k 1 ≤ P → k 2 ≤ P → k 3 ≤ P → k 9 ≤ P → k 10 ≤ P →
      0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
      H*E ≤ R → (k 8*E ≤ B ∨ 3*(k 2*k 4) ≤ 2*(k 3+k 4)*(k 2+(k 3+k 4))) →
      comparisons k → Cut.ClassGlobal k m E R := by
  obtain ⟨H,ph,g⟩ := scalar_global pw B
  refine ⟨H,ph,?_⟩
  intro k m E R hk win a b c d n o he hr hm hy big cond pass
  exact g hk win a b c d n o he hr hm hy big cond (score_nonneg hk hr pass)

theorem abundance_global (pw : 1 ≤ P) :
    ∃ H > 0, ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k P →
      k 0 ≤ P → k 1 ≤ P → k 2 ≤ P → k 3 ≤ P → k 9 ≤ P → k 10 ≤ P →
      0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
      H*E ≤ R → (k 2 ≤ k 4 ∨ k 4 ≤ 2*k 3) →
      ((k 0 ≤ k 10 ∧ k 4 ≤ k 10) ∨ k 4+k 10 ≤ k 9) → Cut.ClassGlobal k m E R := by
  obtain ⟨H,ph,g⟩ := comparison_global pw 1
  refine ⟨H,ph,?_⟩
  intro k m E R hk win a b c d n o he hr hm hy big atp rem
  apply g hk win a b c d n o he hr hm hy big (Or.inr (delay_comparison (hk 2) (hk 3) (hk 4) atp))
  rcases rem with ⟨r,s⟩|r
  · exact Or.inl ⟨r,s,Or.inr atp⟩
  exact Or.inr ⟨r,Or.inr atp⟩

end GrowthTest
end PhaseJet
#print axioms PhaseJet.GrowthTest.score_nonneg
#print axioms PhaseJet.GrowthTest.comparison_global
#print axioms PhaseJet.GrowthTest.abundance_global
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
