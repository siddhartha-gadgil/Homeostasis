import NetSlowCoreTinyFlow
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

set_option maxHeartbeats 1400000 in
theorem bounded_throughput (hk : ∀ i, 0 < k i) (pm : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y j < R) →
      ∀ v ∈ pool E R, velocity j m E R v = 0 → 0 < v 5 → j 8*(m*E) ≤ M →
      j 8*(j 7*v 5) ≤ M → speed j E R < δ → Cut.ClassGlobal j m E R := by
  let L := max 1 (refCap k M)
  have pl : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have h1 := hk 1
  have h2 := hk 2
  have h10 := hk 10
  let r := min 1 (k 1*k 10/(2*k 2))
  have pr : 0 < r := by unfold r; positivity
  obtain ⟨q,pq,tiny⟩ := tiny_flow hk pl
  obtain ⟨σ,ps,large⟩ := effective_through_uniform hk pq pm
  obtain ⟨τ,pt,fast⟩ := smaller_pool hk (div_pos pm pr)
  refine ⟨min q (min σ (min τ 1)),by positivity,?_⟩
  intro j hj eq E R m he hr hm hy v hv steady pj syn flow small
  simp only [lt_min_iff] at small
  obtain ⟨s1,s2,s3,s4⟩ := small
  rcases le_or_gt q (j 8*(j 7*v 5)) with l|l
  · exact large j hj eq E R m he hr hm hy v hv steady syn l flow s2
  rcases le_or_gt m r with b|b
  · apply tiny j hj eq E R m he hr hm hy v hv steady _ l.le s1.le
    have e1 : j 1 = k 1 := congrFun eq 1
    have e2 : j 2 = k 2 := congrFun eq 2
    have e10 : j 10 = k 10 := congrFun eq 10
    have a : 2*j 2*m ≤ j 1*j 10 := by
      rw [e1,e2,e10]
      exact (le_div_iff₀' (by positivity : 0 < 2*k 2)).mp (b.trans (min_le_right _ _))
    have st := (scaled_stock hj hm hv steady (mul_pos (hj 7) pj)
      (b.trans (min_le_left _ _)) a s4.le syn flow).1
    rw [← ref_seven j,eq,ref_seven] at st
    exact st.trans (le_max_right _ _)
  apply fast j hj eq E R m he hr hm hy _ s3
  apply le_trans (mul_le_mul_of_nonneg_left (min_le_left E R) (hj 8).le)
  apply (le_div_iff₀ pr).mpr
  linarith only [syn,mul_le_mul_of_nonneg_left b.le (mul_pos (hj 8) he).le]

#print axioms bounded_throughput

end
end GlobalEnvZ.Crossing.Net.SlowCore
