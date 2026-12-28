import NetSlowCoreAdjustWindow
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


def windowCost (P : ℝ) := 16*outputLimit P*(delayLimit P)^5

set_option maxHeartbeats 2000000 in
theorem uniform_active_pool (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (hm : 0 ≤ m) (hs : Core k m E R S) (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (hp : Growth.PositiveSteady k m E R v) (hv : v ∈ S)
    (hu : u ∈ S) (mx : ∀ z ∈ S, mobile z ≤ Q) (att : mobile u = Q)
    (w : ExchangeWindow k P) (large : Growth.Y k ≤ P*Q)
    (slow : windowCost P*speed k E R*(1+outputLimit P) ≤ 1/2)
    (sm : m ≤ 1) (growth : m*rateLimit P*P ≤ 1) :
    Q ≤ 2*windowCost P*inflow k m E v ∧ inflow k m E v ≤ (1+P)*Q ∧
    Q ≤ 4*windowCost P*rateLimit P*v 0 ∧
    ∀ z ∈ S, stock z ≤ (1+outputLimit P)*Q := by
  have n := hp.1
  have qn : 0 ≤ Q := by
    apply le_trans _ (mx v hv)
    unfold mobile
    linarith only [n 0,n 1,n 2,n 7]
  have pp := zero_lt_one.trans_le w.unit
  obtain ⟨tl,dl,bt,ot⟩ := window_delays hk w
  obtain ⟨ll,cap⟩ := window_output hk w qn large
  have pl := zero_lt_one.trans_le ll
  have cost : poolCost k (outputLimit P) ≤ windowCost P :=
    uniform_pool_cost hk (w.unit.trans tl) ll dl bt ot
  have sl := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right cost (speed_pos hk he hr).le) (add_pos zero_lt_one pl).le).trans slow
  obtain ⟨r,g⟩ := uniform_reserve hk hm sm w.ab w.b w.cd w.f
  have low : m*rateLimit P ≤ k 10 := by
    apply le_of_mul_le_mul_right _ pp
    linarith only [growth,w.oi]
  obtain ⟨q,a⟩ := positive_pool hk he hr hm hs hw hp hv hu mx att pl cap sl (g.trans low)
  have np := pool_cost_pos hk pl
  have nr : 0 < rateLimit P := by unfold rateLimit; positivity
  have ni : 0 ≤ inflow k m E v := add_nonneg (mul_nonneg hm he.le) (mul_pos (hk 7) (n 5)).le
  refine ⟨q.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cost
    (by norm_num : (0:ℝ) ≤ 2)) ni),?_,?_,?_⟩
  · have eq : inflow k m E v = m*mobile v+k 4*v 2 := by
      have e0 := hp.2 0
      have e1 := hp.2 1
      have e2 := hp.2 2
      have e7 := hp.2 7
      simp [envz_field] at e0 e1 e2 e7
      unfold inflow mobile
      linarith only [e0,e1,e2,e7]
    have t : v 2 ≤ Q := by
      have h := mx v hv
      unfold mobile at h
      linarith only [h,n 0,n 1,n 7]
    linarith only [eq,mul_le_mul_of_nonneg_left (mx v hv) hm,
      mul_le_mul_of_nonneg_right sm qn,mul_le_mul w.f t (n 2).le pp.le]
  · have upper := mul_le_mul_of_nonneg_left r np.le
    have nxt := mul_le_mul_of_nonneg_right cost nr.le
    linarith only [a,mul_le_mul_of_nonneg_right (upper.trans nxt) (n 0).le]
  intro z hz
  have y := (active hk he hm hs hw z hz).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (mx z hz) (Cut.factor_pos hk).le)).trans cap)
  unfold stock
  linarith only [y,mx z hz]

#print axioms uniform_active_pool

end
end GlobalEnvZ.Crossing.Net.SlowCore
