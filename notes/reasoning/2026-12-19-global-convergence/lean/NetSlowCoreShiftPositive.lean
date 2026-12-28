import NetSlowCoreShiftMiddle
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



theorem wider_window (hk : ∀ i, 0 < k i) (w : ExchangeWindow k P) (pq : P ≤ Q) :
    ExchangeWindow k Q := by
  have h (i) := mul_le_mul_of_nonneg_right pq (hk i).le
  exact ⟨w.unit.trans pq,w.a.trans (h 0),w.b.trans (h 1),w.c.trans (h 2),
    w.ab.trans (h 1),w.ba.trans (h 0),w.cd.trans (h 3),w.dc.trans (h 2),
    w.f.trans pq,w.fi.trans (h 4),w.oi.trans (h 10)⟩

set_option maxHeartbeats 1500000 in
theorem setpoint_reserve (hk : ∀ i, 0 < k i) (w : ExchangeWindow k P)
    (lo : k 9+k 10 ≤ P*(k 8*v 0)) : Growth.Y k ≤ P^5*v 0 := by
  have pp := zero_lt_one.trans_le w.unit
  have a := hk 0
  have b := hk 1
  have c := hk 2
  have d := hk 3
  have f := hk 4
  have h := hk 8
  have o := hk 10
  have n := add_pos (hk 9) o
  unfold Growth.Y envzACRValue
  rw [div_le_iff₀ (by positivity : 0 < k 1*(k 3+k 4)*k 8*k 10)]
  have cd : k 2 ≤ P*(k 3+k 4) := by linarith only [w.cd,mul_pos pp f]
  have fo : k 4 ≤ P^2*k 10 := by linarith only [w.f,mul_le_mul_of_nonneg_left w.oi pp.le]
  have e := mul_le_mul (mul_le_mul w.ab cd c.le (by positivity)) fo f.le (by positivity)
  linarith only [mul_le_mul e lo n.le (by positivity)]

theorem positive_reserve (pp : 1 ≤ P) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {k : Nine.Rates} {m E R : ℝ} {v : Species},
      (∀ i, 0 < k i) → ExchangeWindow k P → k 10 ≤ P →
      0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
      Growth.PositiveSteady k m E R v → envzCons v = ![E,R] →
      speed k E R < δ → k 9+k 10 ≤ P*(k 8*v 0) → Cut.ClassGlobal k m E R := by
  obtain ⟨δ,L,pδ,_,big⟩ := large_reserve pp
  let Q := max (max P L) (P^5)
  have pq : P ≤ Q := (le_max_left _ _).trans (le_max_left _ _)
  have lq : L ≤ Q := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨ε,pe,mid⟩ := middle_reserve (pp.trans pq)
  refine ⟨min δ ε,lt_min pδ pe,?_⟩
  intro k m E R v hk w o he hr hm hy hp tp slow lo
  obtain ⟨s,t⟩ := lt_min_iff.mp slow
  rcases le_total (L*(k 9+k 10)) (k 8*v 0) with h|h
  · exact big hk w o he hr hm hy hp tp s.le h
  exact mid hk (wider_window hk w pq) he hr hm hy hp tp t
    (lo.trans (mul_le_mul_of_nonneg_right pq (mul_pos (hk 8) (hp.1 0)).le))
    (h.trans (mul_le_mul_of_nonneg_right lq (add_pos (hk 9) (hk 10)).le))
    ((setpoint_reserve hk w lo).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hp.1 0).le))

#print axioms positive_reserve

end
end GlobalEnvZ.Crossing.Net.SlowCore
