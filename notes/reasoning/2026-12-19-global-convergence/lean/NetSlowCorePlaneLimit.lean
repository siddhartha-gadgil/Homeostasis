import NetSlowCorePlaneBounds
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

set_option maxHeartbeats 1600000 in
theorem plane_limit {ε : ℝ} (hk : ∀ i, 0 < k i) (plo : 0 < lo) (phi : 0 < hi)
    (pe : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y j < R) →
        lo ≤ j 8*E → j 8*E ≤ hi → j 7 < δ → ¬ ClassGlobal j m E R →
        m+j 7+j 6+2*j 5*(R+E) ≤ ε ∧ poolSize k hi*max m (j 5*E) ≤ j 7 := by
  let L := ε/8
  let A := (k 8*ceiling k)/lo
  let B := ε/(2*(5+2*A))
  let P := poolSize k hi
  let U := cutoff k L
  have pl : 0 < L := by unfold L; positivity
  have pa : 0 < A := div_pos (mul_pos (hk 8) (ceiling_pos hk)) plo
  have pb : 0 < B := by unfold B; positivity
  have pp : 0 < P := (growth_pools hk phi).1
  have pu : 0 < U := positive hk pl
  refine ⟨min (min P (P*B)) (min U (U/hi)),by positivity,?_⟩
  intro j hj eq E R m he hr hm hy low cap small fail
  obtain ⟨⟨s,t⟩,u,v⟩ := (by simpa only [lt_min_iff] using small :
    (j 7 < P ∧ j 7 < P*B) ∧ j 7 < U ∧ j 7 < U/hi)
  have q : P*min 1 (max m (j 5*E)) ≤ j 7 := by
    by_contra! a
    exact fail ((growth_pools hk phi).2 j hj eq E R m he hr hm hy cap a)
  have l : max m (j 5*E) < 1 := by
    by_contra! a
    rw [min_eq_left a,mul_one] at q
    exact s.not_ge q
  rw [min_eq_right l.le] at q
  refine ⟨?_,q⟩
  have lt : max m (j 5*E) < B := lt_of_mul_lt_mul_left (q.trans_lt t) pp.le
  obtain ⟨ml,bl⟩ := max_lt_iff.mp lt
  have ce : cutoff j L = U := by rw [← cutoff_eq hj,eq,cutoff_eq hk]
  rw [← ce] at u v
  obtain ⟨exit,out⟩ := missing_exit hj he hr hm hy pl phi cap u v fail
  have scale : j 8*ceiling j = k 8*ceiling k := by
    rw [← scaled_ceiling hj,eq,scaled_ceiling hk]
  have y : ceiling j ≤ A*E := by
    apply le_of_mul_le_mul_left _ (hj 8)
    have e : A*lo = k 8*ceiling k := div_mul_cancel₀ _ plo.ne'
    linarith only [scale,e,mul_le_mul_of_nonneg_left low pa.le]
  have bnd : B*(2*(5+2*A)) = ε := div_mul_cancel₀ _ (by positivity)
  unfold L at exit out
  linarith only [exit,out,ml,bl,mul_le_mul_of_nonneg_left y (hj 5).le,
    mul_lt_mul_of_pos_left bl pa,bnd,pe]

#print axioms plane_limit
end SlowCore
end
end GlobalEnvZ.Crossing.Net
