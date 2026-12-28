import NetSlowCoreStockScale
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

set_option maxHeartbeats 1600000 in
theorem through_global (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    (hy : m = 0 → Growth.Y k < R) (hv : v ∈ pool E R) (eq : velocity k m E R v = 0)
    (pq : 0 < q) (syn : k 8*(m*E) ≤ M) (floor : q ≤ k 8*(k 7*v 5))
    (flow : k 8*(k 7*v 5) ≤ M) (big : 1 ≤ B) (base : refCap k M ≤ B)
    (cap : capBound k M ≤ B) (pl : 0 < l) (ll : 8*B*l ≤ q)
    (al : 2*(k 0+1)*k 2*l ≤ k 1*q) (one : k 7 ≤ 1)
    (s1 : k 7*M ≤ q) (s2 : 2*k 2*(k 7*M) ≤ k 1*k 10*q)
    (s3 : k 7*B ≤ q/2) (s4 : k 7*B ≤ k 10*l)
    (s5 : k 7 < bandCut k l B) : Cut.ClassGlobal k m E R := by
  have n : ∀ i, 0 ≤ v i := hv.1
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h7 := hk 7
  have h8 := hk 8
  have h9 := hk 9
  have tot : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun hv.2 0
  have c : v 5 ≤ E := by linarith only [tot,n 0,n 1,n 2,n 3,n 7]
  have ms : m*q ≤ k 7*M := by
    linarith only [mul_le_mul_of_nonneg_left floor hm,
      mul_le_mul_of_nonneg_left syn h7.le,
      mul_le_mul_of_nonneg_left c (show 0 ≤ m*k 7*k 8 by positivity)]
  have mo : m ≤ 1 := le_of_mul_le_mul_right (by linarith only [ms,s1]) pq
  have slow : 2*k 2*m ≤ k 1*k 10 := by
    apply le_of_mul_le_mul_right _ pq
    linarith only [s2,mul_le_mul_of_nonneg_left ms (show 0 ≤ 2*k 2 by positivity)]
  have pj := pos_of_mul_pos_right (pq.trans_le floor) h8.le
  obtain ⟨st,bd⟩ := scaled_stock hk hm hv eq pj mo slow one syn flow
  have top := bd.trans cap
  have pb := zero_lt_one.trans_le big
  have high : k 8*v 0 ≤ B := by
    apply le_trans _ (st.trans base)
    apply mul_le_mul_of_nonneg_left _ h8.le
    unfold stock mobile
    linarith only [n 1,n 2,n 7,n 6]
  have small : k 8*(k 7*stockCap k m E v) ≤ k 7*B := by
    linarith only [mul_le_mul_of_nonneg_left top h7.le]
  apply stock_global hk he hr hm hy hv eq pl pb _ high (mo.trans big) _ top _
    (small.trans s4) (lt_of_le_of_lt (min_le_left _ _) s5)
  · apply le_of_mul_le_mul_left _ (show 0 < 2*(k 0+1)*k 2 by positivity)
    linarith only [al,mul_le_mul_of_nonneg_left floor h1.le,
      mul_le_mul_of_nonneg_left (reference_bounds hk hm hv eq pj mo slow).1 h8.le]
  · have f : velocity k m E R v 6 = 0 := by rw [eq]; rfl
    simp [velocity,envz_field] at f
    have lim : k 7*v 5 ≤ 2*B*v 6 := by
      linarith only [f,mul_nonneg h9.le (n 7),mul_le_mul_of_nonneg_right high (n 6),
        mul_le_mul_of_nonneg_right (mo.trans big) (n 6)]
    apply le_of_mul_le_mul_left _ pb
    linarith only [ll,pq,floor,mul_le_mul_of_nonneg_left lim h8.le]
  linarith only [ll,small,s3,floor]

#print axioms through_global

end
end GlobalEnvZ.Crossing.Net.SlowCore
