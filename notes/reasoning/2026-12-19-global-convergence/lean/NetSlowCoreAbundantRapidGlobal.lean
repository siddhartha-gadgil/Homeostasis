import NetSlowCoreAbundantLagFloor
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



theorem rapid_abundant_global (pw : 1 ≤ P) :
    ∃ C > 0, ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k P →
      k 0 ≤ P → k 1 ≤ P → k 2 ≤ P → k 3 ≤ P → k 9 ≤ P → k 10 ≤ P →
      0 < E → 0 < R → 0 ≤ m →
      C*E ≤ R → C < k 8*E → C < k 7 → C*(k 6+k 7) < k 5*R*k 7 →
      Growth.Y k < R ∧ Cut.ClassGlobal k m E R := by
  have pp := zero_lt_one.trans_le pw
  have widen : P ≤ axisCeiling P := le_add_of_nonneg_right (by positivity)
  obtain ⟨δ,pδ,A,B,low⟩ := Instant.lag_floor (pw.trans widen)
  let C := max 1 (max A (max B (max (P^4*(P+P)) (2/δ))))
  have bounds : 1 ≤ C ∧ A ≤ C ∧ B ≤ C ∧ P^4*(P+P) ≤ C ∧ 2/δ ≤ C := by
    have h : max 1 (max A (max B (max (P^4*(P+P)) (2/δ)))) ≤ C := le_rfl
    simpa only [max_le_iff] using h
  obtain ⟨c1,ca,cb,cy,cs⟩ := bounds
  have pc := zero_lt_one.trans_le c1
  refine ⟨C,pc,?_⟩
  intro k m E R hk w a b c d n o he hr hm big strong fast capture
  have y : Growth.Y k < R := by
    apply lt_of_mul_lt_mul_left _ (hk 8).le
    have er := (le_mul_of_one_le_left he.le c1).trans big
    exact (setpoint_upper hk w).trans_lt
      (((mul_le_mul_of_nonneg_left (add_le_add n o) (pow_pos pp 4).le).trans cy).trans_lt
        (strong.trans_le (mul_le_mul_of_nonneg_left er (hk 8).le)))
  refine ⟨y,?_⟩
  by_contra fail
  have sm : m ≤ axisCeiling P := le_of_not_gt fun h =>
    fail (pool_global hk he hr hm ((axis_ceiling hk hm w o).trans_lt h))
  have win : driftWindow k m (axisCeiling P) :=
    ⟨sm,a.trans widen,b.trans widen,c.trans widen,d.trans widen,w.f.trans widen,n.trans widen,
      o.trans widen⟩
  let v : AbundantTrial (axisCeiling P) :=
    ⟨k,m,E,R,hk,wider_window hk w widen,win,he,hr,hm,fun _ => y,fail⟩
  have floor : δ ≤ transferLag k R :=
    low v ((mul_le_mul_of_nonneg_right ca he.le).trans big) (cb.trans_lt strong)
  have j := hk 7
  have r := mul_pos (hk 5) hr
  unfold transferLag at floor
  rw [le_div_iff₀ (mul_pos r j)] at floor
  have hj := (div_lt_iff₀ pδ).mp (cs.trans_lt fast)
  have h := (div_le_iff₀ pδ).mp cs
  linarith only [floor,mul_lt_mul_of_pos_right hj r,
    mul_le_mul_of_nonneg_right h (add_pos (hk 6) j).le,mul_lt_mul_of_pos_right capture pδ]

#print axioms rapid_abundant_global
end
end GlobalEnvZ.Crossing.Net.SlowCore
