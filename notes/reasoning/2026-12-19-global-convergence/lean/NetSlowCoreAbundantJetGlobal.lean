import NetSlowCoreAbundantJetClosed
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

theorem cutoff (pw : 1 ≤ P) (B : ℝ) {δ : ℝ} (pd : 0 < δ) :
    ∃ H : ℝ, ∀ u : AbundantTrial P, passes δ (pooledRates u.rates u.growth u.regulator) (u.rates 9) →
      H*u.sensor ≤ u.regulator → (u.rates 8*u.sensor ≤ B ∨ Delay.sector u.rates) → False := by
  obtain ⟨a,b,high⟩ := Delay.threshold pw
  obtain ⟨c,low⟩ := finite_cutoff pw (max B b) pd
  refine ⟨max a c,?_⟩
  intro u pass big cond
  have l := low u pass ((mul_le_mul_of_nonneg_right (le_max_right _ _) u.he.le).trans big)
  have s := lt_of_not_ge l
  rcases cond with k|k
  · exact (lt_of_le_of_lt (le_max_left _ _) s).not_ge k
  exact high u k ((mul_le_mul_of_nonneg_right (le_max_left _ _) u.he.le).trans big)
    (lt_of_le_of_lt (le_max_right _ _) s)

theorem global_test (pw : 1 ≤ P) (B : ℝ) {δ : ℝ} (pd : 0 < δ) :
    ∃ H > 0, ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k P →
      k 0 ≤ P → k 1 ≤ P → k 2 ≤ P → k 3 ≤ P → k 9 ≤ P → k 10 ≤ P →
      0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
      H*E ≤ R → (k 8*E ≤ B ∨ 3*(k 2*k 4) ≤ 2*(k 3+k 4)*(k 2+(k 3+k 4))) →
      passes δ (pooledRates k m R) (k 9) → Cut.ClassGlobal k m E R := by
  have pp := zero_lt_one.trans_le pw
  have widen : P ≤ axisCeiling P := le_add_of_nonneg_right (by positivity)
  obtain ⟨H,run⟩ := cutoff (pw.trans widen) B pd
  refine ⟨max 1 H,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro k m E R hk w a b c d n o he hr hm hy big cond pass
  by_contra fail
  have sm : m ≤ axisCeiling P := le_of_not_gt fun h =>
    fail (pool_global hk he hr hm ((axis_ceiling hk hm w o).trans_lt h))
  have win : driftWindow k m (axisCeiling P) :=
    ⟨sm,a.trans widen,b.trans widen,c.trans widen,d.trans widen,w.f.trans widen,n.trans widen,
      o.trans widen⟩
  let u : AbundantTrial (axisCeiling P) :=
    ⟨k,m,E,R,hk,wider_window hk w widen,win,he,hr,hm,hy,fail⟩
  exact run u pass ((mul_le_mul_of_nonneg_right (le_max_right _ _) he.le).trans big) cond

end PhaseJet
#print axioms PhaseJet.global_test
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
