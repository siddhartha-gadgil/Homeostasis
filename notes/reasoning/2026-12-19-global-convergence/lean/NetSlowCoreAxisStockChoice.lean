import NetSlowCoreAxisStockHigh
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



set_option maxHeartbeats 1800000 in
theorem stock_choice (pp : 0 < P) (ps : 0 < s) (pa : 0 < a)
    (pt : 0 < t) (pq : 0 < q) (pb : 0 < b) :
    ∃ ε > 0, ∀ {k : Nine.Rates} {Q E R m : ℝ},
      (∀ i, 0 < k i) → 0 < Q → a*(k 9+k 10) ≤ k 8*min E R →
      k 8*Q ≤ ε*(k 9+k 10) → 0 ≤ m →
      stockLoss P s*Q ≤ t*E ∧ stockLoss P s*Q ≤ t*R ∧
      k 8*Q*(outputLimit P*passageSize P) ≤ t*(k 9+k 10) ∧
      (m*E ≤ 2*P*Q → ∃ H ≥ Q, k 8*H ≤ q*(k 9+k 10) ∧
        m*(k 9+k 10) ≤ k 8*H*centerLimit P ∧
        k 8*H*interiorLimit P t ≤ b*(k 9+k 10) ∧ 32*k 8*H ≤ t*(k 9+k 10)) := by
  have pc : 0 < centerLimit P := by unfold centerLimit centerSlope; positivity
  let f := 1+2*P/(a*centerLimit P)
  have pf : 0 < f := by unfold f; positivity
  have pl : 0 < stockLoss P s := by unfold stockLoss; positivity
  have po : 0 < outputLimit P*passageSize P := by unfold outputLimit passageSize; positivity
  have pi := interior_limit_pos pp pt
  let ε := min (t*a/stockLoss P s) (min (t/(outputLimit P*passageSize P))
    (min (q/f) (min (b/(f*interiorLimit P t)) (t/(32*f)))))
  have h : ε ≤ min (t*a/stockLoss P s) (min (t/(outputLimit P*passageSize P))
    (min (q/f) (min (b/(f*interiorLimit P t)) (t/(32*f))))) := le_rfl
  simp only [le_min_iff, le_div_iff₀ pl, le_div_iff₀ po, le_div_iff₀ pf,
    le_div_iff₀ (mul_pos pf pi), le_div_iff₀ (show 0 < 32*f by positivity)] at h
  obtain ⟨hl,ho,hq,hi,ht⟩ := h
  refine ⟨ε,by unfold ε; positivity,?_⟩
  intro k Q E R m hk pQ axes dose hm
  have n := add_pos (hk 9) (hk 10)
  have lo : stockLoss P s*Q ≤ t*min E R := by
    apply le_of_mul_le_mul_left _ (hk 8)
    linarith only [mul_le_mul_of_nonneg_right dose pl.le,mul_le_mul_of_nonneg_right hl n.le,
      mul_le_mul_of_nonneg_left axes pt.le]
  refine ⟨lo.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) pt.le),
    lo.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) pt.le),?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right dose po.le,mul_le_mul_of_nonneg_right ho n.le]
  intro supply
  have big : 1 ≤ f := le_add_of_nonneg_right (by positivity)
  refine ⟨f*Q, le_mul_of_one_le_left pQ.le big,?_,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right dose pf.le,mul_le_mul_of_nonneg_right hq n.le]
  · have e := axes.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (hk 8).le)
    have g : 2*P ≤ a*f*centerLimit P := by
      unfold f
      field_simp
      linarith only [mul_pos pa pc]
    apply le_of_mul_le_mul_left _ pa
    linarith only [mul_le_mul_of_nonneg_left e hm,mul_le_mul_of_nonneg_left supply (hk 8).le,
      mul_le_mul_of_nonneg_right g (mul_pos (hk 8) pQ).le]
  · linarith only [mul_le_mul_of_nonneg_right dose (mul_pos pf pi).le,
      mul_le_mul_of_nonneg_right hi n.le]
  · linarith only [mul_le_mul_of_nonneg_right dose pf.le,mul_le_mul_of_nonneg_right ht n.le]

#print axioms stock_choice
end
end GlobalEnvZ.Crossing.Net.SlowCore
