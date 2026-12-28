import NetSlowCoreThinOffsetScale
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


set_option maxHeartbeats 2200000 in
theorem offset_global (pp : 1 ≤ P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k : Nine.Rates} {m E R : ℝ} {v : Species},
      (∀ i, 0 < k i) → ExchangeWindow k P → k 10 ≤ P →
      0 < E → 0 < R → 0 < m →
      Growth.PositiveSteady k m E R v → envzCons v = ![E,R] →
      speed k E R < δ → driftCost (2*P)*speed k E R ≤ driftWeight k m v →
      Cut.ClassGlobal k m E R := by
  let T := 2*P
  have pt : P ≤ T := by unfold T; linarith
  have ut := pp.trans pt
  let X := outputLimit T
  let B := 2*(9+2*X)*swingCost T
  let C := driftCost T*swingCost T
  let Q := max T (max X (max (B+1) C))
  have tq : T ≤ Q := le_max_left _ _
  have xq : X ≤ Q := le_trans (le_max_left _ _) (le_max_right _ _)
  have bq : B+1 ≤ Q := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have cq : C ≤ Q := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have pq := pt.trans tq
  have qp := zero_lt_one.trans_le (pp.trans pq)
  obtain ⟨δ,pδ,run⟩ := thin_failure (pp.trans pq)
  refine ⟨min δ (1/Q),lt_min pδ (one_div_pos.mpr qp),?_⟩
  intro k m E R v hk w o he hr pm hp tp slow enough
  obtain ⟨s,t⟩ := lt_min_iff.mp slow
  have wt := wider_window hk w pt
  have py := Growth.Y_pos hk
  have lim := (window_output hk wt py.le
    (show Growth.Y k ≤ T*Growth.Y k by linarith only [mul_le_mul_of_nonneg_right ut py.le])).2
  have fac : Cut.factor k ≤ X := by
    apply le_of_mul_le_mul_right _ py
    exact le_trans (le_add_of_nonneg_left py.le) lim
  have small : Cut.factor k*(1/Q) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ qp,mul_one,one_mul]
    exact fac.trans xq
  have tiny : 2*(9+2*Cut.factor k)*swingCost T*(1/Q) < 1 := by
    rw [← mul_div_assoc,div_lt_iff₀ qp]
    unfold B at bq
    linarith only [bq,mul_le_mul_of_nonneg_right fac (swing_pos ut).le]
  have absorb : C*(1/Q) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ qp,mul_one,one_mul]
    exact cq
  have hy : m = 0 → Growth.Y k < R := fun h => False.elim (pm.ne' h)
  by_contra bad
  apply bad
  apply Cut.class_global hk he hr pm.le hy
  intro S hs hw
  have hs' := core_with hs hp tp
  have hw' : m = 0 → ∀ z ∈ insert v S, 0 < Critical.W k z :=
    fun h => False.elim (pm.ne' h)
  have r := run hk (wider_window hk w pq) (o.trans pq) he hr pm.le hy s bad _ hs' hw'
  have cap (z) (hz : z ∈ insert v S) : mobile z ≤ 1/Q*Growth.Y k := by
    rw [one_div,mul_comm,← div_eq_mul_inv,le_div_iff₀ qp,mul_comm]
    exact (r z hz).le
  have hv := mem_insert v S
  have y : v 6 ≤ 2*Growth.Y k := by
    linarith only [active hk he pm.le hs' hw' v hv,
      mul_le_mul_of_nonneg_left (cap v hv) (Cut.factor_pos hk).le,
      mul_le_mul_of_nonneg_right small py.le]
  have low : k 8*v 6 ≤ T^4*(k 9+k 10) := by
    unfold T
    linarith only [mul_le_mul_of_nonneg_left y (hk 8).le,setpoint_upper hk w,
      mul_pos (pow_pos (zero_lt_one.trans_le pp) 4) (add_pos (hk 9) (hk 10))]
  have eqv (u : Species) (hu : u ∈ S) : u = v := by
    obtain ⟨a,ha,mx⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩
      (show Continuous (fun z => mag5 (z-v)) by unfold mag5 size; fun_prop).continuousOn
    let M := mag5 (a-v)
    have bd (z) (hz : z ∈ S) : mag5 (z-v) ≤ M := mx hz
    have tight : M ≤ 0 := by
      by_contra! pos
      exact (offset_scale hk he hr pm.le hs hw hp tp wt (o.trans pt) low ha bd pos
        (one_div_pos.mpr qp) t.le (fun z hz => cap z (mem_insert_of_mem v hz))
        small tiny absorb).not_ge enough
    have c := nonpos_of_mul_nonpos_right ((c_peak hk pm.le hs hp tp bd hu).trans
      (mul_nonpos_of_nonneg_of_nonpos (speed_pos hk he hr).le tight)) (hk 7)
    have l := (bd u hu).trans tight
    obtain ⟨h3,h4⟩ := pools (hs.totals u hu) tp
    unfold mag5 size at l
    have az := vanish (v := fun i => |(u-v) i|) (fun _ => abs_nonneg _) h3 h4
      (by unfold AllCapture.total; linarith only [l,c])
    ext i
    exact sub_eq_zero.mp (abs_eq_zero.mp (congrFun az i))
  exact fun a ha b hb => (eqv a ha).trans (eqv b hb).symm

#print axioms offset_global
end
end GlobalEnvZ.Crossing.Net.SlowCore
