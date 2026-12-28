import NetSlowCoreAbundantJetGraphCollapse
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

theorem extended_global (pw : 1 ≤ P) (B : ℝ) :
    ∃ H > 0, ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k P →
      k 0 ≤ P → k 1 ≤ P → k 2 ≤ P → k 3 ≤ P → k 9 ≤ P → k 10 ≤ P →
      0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
      H*E ≤ R → (k 8*E ≤ B ∨ k 0 ≤ 6*k 4 ∨ 3*(k 2*k 4) ≤ 2*(k 3+k 4)*(k 2+(k 3+k 4))) →
      0 ≤ score k R → Cut.ClassGlobal k m E R := by
  have widen : P ≤ axisCeiling P := le_add_of_nonneg_right (by positivity)
  obtain ⟨A,D,high⟩ := graph_threshold (pw.trans widen)
  obtain ⟨H,ph,low⟩ := scalar_global pw (max B D)
  refine ⟨max A H,ph.trans_le (le_max_right _ _),?_⟩
  intro k m E R hk w a b c d n o he hr hm hy big cond pass
  have l := low hk w a b c d n o he hr hm hy
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) he.le).trans big)
  rcases cond with bound|small|sector
  · exact l (Or.inl (bound.trans (le_max_left _ _))) pass
  · rcases le_or_gt (k 8*E) D with bound|strong
    · exact l (Or.inl (bound.trans (le_max_right _ _))) pass
    by_contra fail
    have sm : m ≤ axisCeiling P := le_of_not_gt fun h =>
      fail (pool_global hk he hr hm ((axis_ceiling hk hm w o).trans_lt h))
    have win : driftWindow k m (axisCeiling P) :=
      ⟨sm,a.trans widen,b.trans widen,c.trans widen,d.trans widen,w.f.trans widen,n.trans widen,
        o.trans widen⟩
    let u : AbundantTrial (axisCeiling P) :=
      ⟨k,m,E,R,hk,wider_window hk w widen,win,he,hr,hm,hy,fail⟩
    exact high u small ((mul_le_mul_of_nonneg_right (le_max_left _ _) he.le).trans big) strong
  exact l (Or.inr sector) pass

theorem full_comparison_global (pw : 1 ≤ P) :
    ∃ H > 0, ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k P →
      k 0 ≤ P → k 1 ≤ P → k 2 ≤ P → k 3 ≤ P → k 9 ≤ P → k 10 ≤ P →
      0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
      H*E ≤ R → comparisons k → Cut.ClassGlobal k m E R := by
  obtain ⟨H,ph,g⟩ := extended_global pw 1
  refine ⟨H,ph,?_⟩
  intro k m E R hk w a b c d n o he hr hm hy big reg
  apply g hk w a b c d n o he hr hm hy big _ (score_nonneg hk hr reg)
  right
  have e : k 0 ≤ 6*k 4 ∨ k 2 ≤ k 4 ∨ k 4 ≤ 2*k 3 := by
    rcases reg with ⟨_,_,small|atp⟩|⟨_,r⟩
    · exact Or.inl (by linarith only [small,hk 4])
    · exact Or.inr atp
    exact r
  exact e.imp_right (delay_comparison (hk 2) (hk 3) (hk 4))

end GrowthTest
end PhaseJet
#print axioms PhaseJet.GrowthTest.extended_global
#print axioms PhaseJet.GrowthTest.full_comparison_global
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
