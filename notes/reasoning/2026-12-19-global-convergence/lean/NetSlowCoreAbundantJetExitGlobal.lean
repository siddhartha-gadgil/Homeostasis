import NetSlowCoreAbundantJetExitLimit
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

theorem exit_global_of_sign (sign : ShorterSign) (pw : 1 ≤ P) :
    ∃ H > 0, ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k P →
      k 0 ≤ P → k 1 ≤ P → k 2 ≤ P → k 3 ≤ P → k 9 ≤ P → k 10 ≤ P →
      0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
      H*E ≤ R → exitRegion k (k 9) → Cut.ClassGlobal k m E R := by
  have widen : P ≤ axisCeiling P := le_add_of_nonneg_right (by positivity)
  obtain ⟨A,D,adp⟩ := graph_threshold (pw.trans widen)
  obtain ⟨T,S,atp⟩ := Delay.threshold (pw.trans widen)
  obtain ⟨H,low⟩ := exit_cutoff sign (pw.trans widen) (max D S)
  let W := max 1 (max H (max A T))
  have l : 1 ≤ W ∧ H ≤ W ∧ A ≤ W ∧ T ≤ W := by
    simpa only [max_le_iff] using (show max 1 (max H (max A T)) ≤ W from le_rfl)
  refine ⟨W,zero_lt_one.trans_le l.1,?_⟩
  intro k m E R hk w a b c d n o he hr hm hy big reg
  by_contra fail
  have sm : m ≤ axisCeiling P := le_of_not_gt fun h =>
    fail (pool_global hk he hr hm ((axis_ceiling hk hm w o).trans_lt h))
  have win : driftWindow k m (axisCeiling P) :=
    ⟨sm,a.trans widen,b.trans widen,c.trans widen,d.trans widen,w.f.trans widen,n.trans widen,
      o.trans widen⟩
  let u : AbundantTrial (axisCeiling P) :=
    ⟨k,m,E,R,hk,wider_window hk w widen,win,he,hr,hm,hy,fail⟩
  have bound {r : ℝ} (i : r ≤ W) : r*E ≤ R := (mul_le_mul_of_nonneg_right i he.le).trans big
  have strong := lt_of_not_ge (low u reg (bound l.2.1))
  rcases reg.2 with slow|cond
  · exact adp u slow (bound l.2.2.1) ((le_max_left _ _).trans_lt strong)
  exact atp u (delay_comparison (hk 2) (hk 3) (hk 4) cond) (bound l.2.2.2)
    ((le_max_right _ _).trans_lt strong)

end GrowthTest
end PhaseJet
#print axioms PhaseJet.GrowthTest.exit_global_of_sign
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
