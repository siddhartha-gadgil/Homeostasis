import NetSlowCoreRangeLow
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace SlowCore

open Critical AllCapture
open Critical.Cut
variable {b g d f w q t H C D Q T h lo hi : ℝ}

set_option maxHeartbeats 1400000 in
theorem all_pools (hk : ∀ i, 0 < k i) (plo : 0 < lo) (phi : 0 < hi) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y j < R) →
        lo ≤ j 5*E → j 5*E ≤ hi → j 8*E ≤ hi → j 7 < δ → ClassGlobal j m E R := by
  obtain ⟨ε,pe,run⟩ := range_low hk plo phi
  let q := min 1 (ε/2)
  have pq : 0 < q := lt_min zero_lt_one (half_pos pe)
  let d := 2/k 0
  let g := (1+k 1*d)/k 2
  let b := (1+k 3*g)/k 4
  let f := (1+(2*k 9+k 10)*(b+g+d)+k 9)/k 10
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h5 := hk 5
  have h6 := hk 6
  have h7 := hk 7
  have h8 := hk 8
  have h9 := hk 9
  have h10 := hk 10
  have pd : 0 < d := by unfold d; positivity
  have pg : 0 < g := by unfold g; positivity
  have pb : 0 < b := by unfold b; positivity
  have pf : 0 < f := by unfold f; positivity
  have pw : 0 < top b g d f := by unfold top; positivity
  let δ := min q (min (q/(hi*(2*f+1))) (q*min b f/(top b g d f*(b+g+top b g d f))))
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro j hj eq E R m he hr hm hy l u v small
  rcases le_total m q with low|high
  · apply run j hj eq E R m he hr hm hy l u v
    have a : q ≤ ε/2 := min_le_right _ _
    linarith only [a,low,show j 7 < q from small.trans_le (min_le_left _ _)]
  have e0 : j 0 = k 0 := congrFun eq 0
  have e1 : j 1 = k 1 := congrFun eq 1
  have e2 : j 2 = k 2 := congrFun eq 2
  have e3 : j 3 = k 3 := congrFun eq 3
  have e4 : j 4 = k 4 := congrFun eq 4
  have e9 : j 9 = k 9 := congrFun eq 9
  have e10 : j 10 = k 10 := congrFun eq 10
  obtain ⟨_,s,r⟩ := (show j 7 < q ∧ j 7 < q/(hi*(2*f+1)) ∧
    j 7 < q*min b f/(top b g d f*(b+g+top b g d f)) by simpa only [δ,lt_min_iff] using small)
  refine any_high hj he hr pb pg pd pf ?_ ?_ ?_ ?_ pq (min_le_left _ _) high ?_ ?_
  · rw [e0]; unfold d; field_simp
  · rw [e2,e1]; unfold g; field_simp
  · rw [e4,e3]; unfold b; field_simp
  · rw [e10,e9]; unfold f; field_simp
  · have a := (lt_div_iff₀ (by positivity : 0 < hi*(2*f+1))).mp s
    have p := hj 7
    linarith only [a,mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ j 7*(2*f+1))]
  rw [mul_comm]
  exact (lt_div_iff₀ (by positivity)).mp r

#print axioms all_pools
end SlowCore
end
end GlobalEnvZ.Crossing.Net
