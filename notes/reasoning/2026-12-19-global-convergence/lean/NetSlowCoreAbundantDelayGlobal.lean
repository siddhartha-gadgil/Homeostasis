import NetSlowCoreAbundantDelayExclude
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



namespace Delay
theorem threshold (pw : 1 ≤ P) :
    ∃ A B : ℝ, ∀ u : AbundantTrial P, sector u.rates →
      A*u.sensor ≤ u.regulator → B < u.rates 8*u.sensor → False := by
  by_contra! bad
  have esc : escapes P (fun u => sector u.rates) := by
    intro A B
    obtain ⟨u,h,g,r,_⟩ := bad A B
    exact ⟨u,h,g,r⟩
  obtain ⟨L,_,q,x,h,_,c⟩ := moving_obstruction pw esc
  apply exclude pw h
  have cl : IsClosed {r | sector r} := by
    unfold sector
    exact isClosed_le (by fun_prop) (by fun_prop)
  exact closure_minimal (by rintro _ ⟨u,hu,rfl⟩; exact hu) cl c


end Delay

theorem strong_abundant_global (pw : 1 ≤ P) :
    ∃ C > 0, ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k P →
      k 0 ≤ P → k 1 ≤ P → k 2 ≤ P → k 3 ≤ P → k 9 ≤ P → k 10 ≤ P →
      0 < E → 0 < R → 0 ≤ m →
      C*E ≤ R → C < k 8*E → 3*(k 2*k 4) ≤ 2*(k 3+k 4)*(k 2+(k 3+k 4)) →
      Growth.Y k < R ∧ Cut.ClassGlobal k m E R := by
  have pp := zero_lt_one.trans_le pw
  have widen : P ≤ axisCeiling P := le_add_of_nonneg_right (by positivity)
  obtain ⟨A,B,low⟩ := Delay.threshold (pw.trans widen)
  let C := max 1 (max A (max B (P^4*(P+P))))
  have bounds : 1 ≤ C ∧ A ≤ C ∧ B ≤ C ∧ P^4*(P+P) ≤ C := by
    have h : max 1 (max A (max B (P^4*(P+P)))) ≤ C := le_rfl
    simpa only [max_le_iff] using h
  obtain ⟨c1,ca,cb,cy⟩ := bounds
  have pc := zero_lt_one.trans_le c1
  refine ⟨C,pc,?_⟩
  intro k m E R hk w a b c d n o he hr hm big strong cond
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
  exact low v cond ((mul_le_mul_of_nonneg_right ca he.le).trans big) (cb.trans_lt strong)

theorem delay_comparison {D F : ℝ} (hc : 0 < C) (hd : 0 < D) (hf : 0 < F)
    (h : C ≤ F ∨ F ≤ 2*D) : 3*(C*F) ≤ 2*(D+F)*(C+(D+F)) := by
  rcases h with h|h
  · linarith only [mul_le_mul_of_nonneg_right h hf.le,sq_nonneg D,sq_nonneg F,
      mul_pos hc hd,mul_pos hd hf]
  linarith only [mul_le_mul_of_nonneg_left h hc.le,sq_nonneg (D+F)]

#print axioms delay_comparison
#print axioms Delay.threshold
#print axioms strong_abundant_global
end
end GlobalEnvZ.Crossing.Net.SlowCore
