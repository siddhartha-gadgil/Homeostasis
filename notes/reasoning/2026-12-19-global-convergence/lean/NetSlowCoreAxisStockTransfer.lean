import NetSlowCoreAxisPairGlobal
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



theorem stock_transfer (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m) (hs : Core k m E R S)
    (cap : ∀ z ∈ S, mobile z ≤ Q) (hu : u ∈ S)
    (w : ExchangeWindow k P) (o : k 10 ≤ P) (small : 2*Q ≤ E)
    (ps : 0 < s) (fast : s ≤ speed k E R) :
    m ≤ P ∧ m*E ≤ 2*P*Q ∧ u 5 ≤ 3*P/s*Q ∧
    s*u 3*u 4 ≤ 3*P*Q*(R+E) := by
  have n := hs.nonneg u hu
  have pq := (mobile_parts n (cap u hu)).1
  have pp := zero_lt_one.trans_le w.unit
  have e := thin_supply hk hm hs cap hu
  have b : m*E ≤ 2*P*Q := by
    unfold Cut.total at e
    linarith only [e,mul_le_mul_of_nonneg_left small hm,
      mul_le_mul_of_nonneg_right w.f pq,mul_nonneg hm (n 6),mul_nonneg hm (n 7)]
  have f : m ≤ P := by
    apply le_of_mul_le_mul_right _ he
    linarith only [b,mul_le_mul_of_nonneg_left small pp.le]
  have a : thinCost k m Q ≤ 3*P*Q :=
    mul_le_mul_of_nonneg_right (by linarith only [o,w.f,f]) pq
  have j := fast.trans (min_le_left _ _)
  have c : k 7*u 5 ≤ 3*P*Q := by
    linarith only [(thin_delivery hk hm hs cap hu).trans a,mul_nonneg hm (n 5)]
  refine ⟨f,b,?_,?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ ps]
    linarith only [c,mul_le_mul_of_nonneg_right j (n 5)]
  have v := (net_upper hk hm hs cap hu).trans a
  unfold netTransfer at v
  have g := fast.trans (min_le_right _ _)
  have l := add_pos (hk 6) (hk 7)
  rw [le_div_iff₀ l] at g
  have d : k 7*(k 5*u 3*u 4) ≤ (k 6+k 7)*(3*P*Q) := by
    linarith only [mul_le_mul_of_nonneg_left v (hk 7).le,mul_le_mul_of_nonneg_left c (hk 6).le]
  apply le_of_mul_le_mul_left _ l
  linarith only [mul_le_mul_of_nonneg_right g (mul_nonneg (n 3) (n 4)),
    mul_le_mul_of_nonneg_right d (add_pos hr he).le]

#print axioms stock_transfer
end
end GlobalEnvZ.Crossing.Net.SlowCore
