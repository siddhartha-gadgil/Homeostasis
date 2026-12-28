import NetSlowCoreThinPoolScale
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


theorem thinPoolCost_pos (pp : 1 ≤ P) : 0 < thinPoolCost P := by
  have p := zero_lt_one.trans_le pp
  unfold thinPoolCost equilibriumCost adpCost reserveCost offsetCost spanCost carry
  positivity

set_option maxHeartbeats 1800000 in
theorem linear_failure (pp : 1 ≤ P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k P → k 10 ≤ P →
      0 < E → 0 < R → 0 < m → speed k E R < δ → ¬ Cut.ClassGlobal k m E R →
      m < driftCost (2*P)*speed k E R ∧
      ∀ S, Core k m E R S → ∀ z ∈ S,
        mobile z ≤ thinPoolCost P*(1+driftCost (2*P))*speed k E R*Growth.Y k := by
  let Q := max P (outputLimit P)
  have pq : P ≤ Q := le_max_left _ _
  have uq := pp.trans pq
  have ut : 1 ≤ 2*P := by linarith
  have pd := driftCost_pos ut
  obtain ⟨δ,pδ,run⟩ := thin_failure uq
  obtain ⟨ε,pε,gl⟩ := offset_global pp
  refine ⟨min δ (min ε (1/driftCost (2*P))),lt_min pδ (lt_min pε (one_div_pos.mpr pd)),?_⟩
  intro k m E R hk w o he hr pm slow bad
  obtain ⟨s,t⟩ := lt_min_iff.mp slow
  obtain ⟨a,b⟩ := lt_min_iff.mp t
  have hy : m = 0 → Growth.Y k < R := fun h => False.elim (pm.ne' h)
  obtain ⟨v,hp,tp⟩ := positive_reference hk he hr pm.le hy
  have l : driftWeight k m v < driftCost (2*P)*speed k E R :=
    lt_of_not_ge (fun h => bad (gl hk w o he hr pm hp tp a h))
  have ml : m < driftCost (2*P)*speed k E R :=
    lt_trans (lt_add_of_pos_right m (mul_pos (Critical.coeff hk).2.2.2 (hp.1 0))) l
  have sm : m ≤ 1 := by linarith only [ml,(lt_div_iff₀ pd).mp b]
  refine ⟨ml,?_⟩
  intro S hs z hz
  have hs' := core_with hs hp tp
  have hw' : m = 0 → ∀ i ∈ insert v S, 0 < Critical.W k i :=
    fun h => False.elim (pm.ne' h)
  have r := run hk (wider_window hk w pq) (o.trans pq) he hr pm.le hy s bad _ hs' hw'
  have py := Growth.Y_pos hk
  have lim := (window_output hk w py.le
    (show Growth.Y k ≤ P*Growth.Y k by linarith only [mul_le_mul_of_nonneg_right pp py.le])).2
  have fac : Cut.factor k ≤ Q := by
    apply le_trans _ (le_max_right _ _)
    apply le_of_mul_le_mul_right _ py
    exact le_trans (le_add_of_nonneg_left py.le) lim
  have mn (i) (hi : i ∈ insert v S) : 0 ≤ mobile i := by
    have n := hs'.nonneg i hi
    unfold mobile
    linarith only [n 0,n 1,n 2,n 7]
  have cap (i) (hi : i ∈ insert v S) : mobile i ≤ Growth.Y k := by
    linarith only [r i hi,mul_le_mul_of_nonneg_right uq (mn i hi)]
  have y (i) (hi : i ∈ insert v S) : i 6 ≤ 2*Growth.Y k := by
    linarith only [active hk he pm.le hs' hw' i hi,r i hi,
      mul_le_mul_of_nonneg_right fac (mn i hi)]
  apply (thin_pool_scale hk pm.le he hr w o sm hs' (mem_insert v S) hp tp cap y
    (mem_insert_of_mem v hz)).trans
  linarith only [mul_lt_mul_of_pos_right l (mul_pos (thinPoolCost_pos pp) py)]

#print axioms linear_failure
end
end GlobalEnvZ.Crossing.Net.SlowCore
