import NetSlowCoreAxisStockTransfer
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



def stockLoss (P s : ℝ) := 2+18*P/s

theorem stock_output (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (hm : 0 ≤ m) (hs : Core k m E R S)
    (cap : ∀ z ∈ S, mobile z ≤ Q) (hu : u ∈ S)
    (w : ExchangeWindow k P) (o : k 10 ≤ P)
    (ps : 0 < s) (fast : s ≤ speed k E R)
    (et : stockLoss P s*Q ≤ t*E) (lt : t ≤ 1/2) (rt : stockLoss P s*Q ≤ t*R) :
    m*E ≤ 2*P*Q ∧ (1-t)*R ≤ u 6 := by
  have n := hs.nonneg u hu
  have pq := (mobile_parts n (cap u hu)).1
  have pp := zero_lt_one.trans_le w.unit
  unfold stockLoss at rt et
  rw [add_mul,div_mul_eq_mul_div,← le_sub_iff_add_le',div_le_iff₀ ps] at rt et
  have e : 2*(Q+3*P/s*Q) ≤ E := by
    rw [div_mul_eq_mul_div]
    field_simp
    linarith only [et,mul_le_mul_of_nonneg_right lt (mul_pos he ps).le,
      mul_nonneg pp.le pq,mul_nonneg ps.le pq]
  have small : 2*Q ≤ E := by linarith only [e,mul_nonneg (by positivity : 0 ≤ 3*P/s) pq]
  obtain ⟨_,mE,c,b⟩ := stock_transfer hk he hr hm hs cap hu w o small ps fast
  have eq : mobile u+u 3+u 5 = E := by
    have a : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (hs.totals u hu) 0
    unfold mobile
    linarith only [a]
  have p : E ≤ 2*u 3 := by linarith only [e,c,eq,cap u hu]
  have h : s*E*u 4 ≤ 6*P*Q*(R+E) := by
    linarith only [b,mul_le_mul_of_nonneg_right p (mul_nonneg ps.le (n 4))]
  have tr : u 4+u 5+u 6+u 7 = R := congrFun (hs.totals u hu) 1
  refine ⟨mE,?_⟩
  have a : s*u 5 ≤ 3*P*Q := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ps] at c
    linarith only [c]
  apply le_of_mul_le_mul_left _ (mul_pos ps he)
  linarith only [congrArg (fun x => s*E*x) tr,h,mul_le_mul_of_nonneg_left a he.le,
    mul_le_mul_of_nonneg_left (mobile_parts n (cap u hu)).2.2 (mul_pos ps he).le,
    mul_le_mul_of_nonneg_left rt he.le,mul_le_mul_of_nonneg_left et hr.le,mul_nonneg (mul_pos ps hr).le pq,mul_nonneg (mul_pos pp hr).le pq]

#print axioms stock_output
end
end GlobalEnvZ.Crossing.Net.SlowCore
