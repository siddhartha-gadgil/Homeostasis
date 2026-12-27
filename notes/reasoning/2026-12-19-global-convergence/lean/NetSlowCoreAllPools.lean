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

def poolSize (k : Nine.Rates) (hi : ℝ) :=
  let q := min 1 (lowSize k hi/2)
  let d := 2/k 0
  let g := (1+k 1*d)/k 2
  let b := (1+k 3*g)/k 4
  let f := (1+(2*k 9+k 10)*(b+g+d)+k 9)/k 10
  min q (min (q/(hi*(2*f+1))) (q*min b f/(top b g d f*(b+g+top b g d f))))

set_option maxHeartbeats 1400000 in
theorem growth_pools (hk : ∀ i, 0 < k i) (phi : 0 < hi) :
    let δ := poolSize k hi
    0 < δ ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y j < R) →
        j 8*E ≤ hi → j 7 < δ*min 1 (max m (j 5*E)) → ClassGlobal j m E R := by
  let ε := lowSize k hi
  obtain ⟨pe,run⟩ := range_low hk phi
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
  change 0 < δ ∧ _
  refine ⟨by unfold δ; positivity,?_⟩
  intro j hj eq E R m he hr hm hy v small
  change j 7 < δ*min 1 (max m (j 5*E)) at small
  let l := min 1 (max m (j 5*E))
  have pl : 0 < l := lt_min zero_lt_one ((mul_pos (hj 5) he).trans_le (le_max_right _ _))
  have one : l ≤ 1 := min_le_left _ _
  have lim := (div_lt_iff₀ pl).mpr small
  rcases lt_or_ge m (q*l) with low|high
  · have mm : m < j 5*E := by
      have lt := low.trans_le (mul_le_of_le_one_left pl.le (show q ≤ 1 from min_le_left _ _))
      by_contra! ge
      exact lt.not_ge ((min_le_right _ _).trans_eq (max_eq_left ge))
    apply run j hj eq E R m he hr hm hy v
    have a : q ≤ ε/2 := min_le_right _ _
    have z : j 7 < q*l := small.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) pl.le)
    rw [← max_eq_right mm.le]
    change m+j 7 ≤ ε*l
    linarith only [mul_le_mul_of_nonneg_right a pl.le,low,z]
  have e0 : j 0 = k 0 := congrFun eq 0
  have e1 : j 1 = k 1 := congrFun eq 1
  have e2 : j 2 = k 2 := congrFun eq 2
  have e3 : j 3 = k 3 := congrFun eq 3
  have e4 : j 4 = k 4 := congrFun eq 4
  have e9 : j 9 = k 9 := congrFun eq 9
  have e10 : j 10 = k 10 := congrFun eq 10
  obtain ⟨_,s,r⟩ := (show j 7/l < q ∧ j 7/l < q/(hi*(2*f+1)) ∧
    j 7/l < q*min b f/(top b g d f*(b+g+top b g d f)) by simpa only [δ,lt_min_iff] using lim)
  refine any_high hj he hr pb pg pd pf ?_ ?_ ?_ ?_ (mul_pos pq pl) ((mul_le_of_le_one_right pq.le one).trans (min_le_left _ _)) high ?_ ?_
  · rw [e0]; unfold d; field_simp
  · rw [e2,e1]; unfold g; field_simp
  · rw [e4,e3]; unfold b; field_simp
  · rw [e10,e9]; unfold f; field_simp
  · have a := (lt_div_iff₀ (by positivity : 0 < hi*(2*f+1))).mp s
    field_simp at a
    have p := hj 7
    linarith only [a,mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ j 7*(2*f+1))]
  have a := (lt_div_iff₀ (by positivity : 0 < top b g d f*(b+g+top b g d f))).mp r
  field_simp at a
  linarith only [a]

theorem all_pools (hk : ∀ i, 0 < k i) (phi : 0 < hi) :
    let δ := poolSize k hi
    0 < δ ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y j < R) →
        j 8*E ≤ hi → j 7 < δ*min 1 (j 5*E) → ClassGlobal j m E R := by
  obtain ⟨p,r⟩ := growth_pools hk phi
  refine ⟨p,?_⟩
  intro j hj eq E R m he hr hm hy v small
  exact r j hj eq E R m he hr hm hy v (small.trans_le
    (mul_le_mul_of_nonneg_left (min_le_min le_rfl (le_max_right _ _)) p.le))

#print axioms growth_pools
#print axioms all_pools
end SlowCore
end
end GlobalEnvZ.Crossing.Net
