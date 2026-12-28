import NetSlowCoreBoundaryLate
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Critical

theorem barrier (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (h : Critical.Core k m E R S) (hw : m = 0 → ∀ x ∈ S, 0 < Critical.W k x)
    (x : Species) (hx : x ∈ S) : min (R-Growth.Y k) (E+R) ≤ Critical.W k x := by
  have u := support_of_core h ⟨x,hx⟩
  obtain ⟨v,hv,ma,d⟩ := u.peak (fun a => -Critical.W k a) (Critical.continuous_W k).neg
    (fun z f hd => (Critical.W_deriv z f 0 (hasDerivAt_pi.mp hd)).neg)
  apply le_trans _ (neg_le_neg_iff.mp (ma x hx))
  by_contra! bad
  rw [neg_eq_zero,Critical.drift hk] at d
  obtain ⟨r,e⟩ := lt_min_iff.mp bad
  have n := h.nonneg v hv
  have pos : 0 < v 6 - Growth.Y k := by
    linarith only [(u.mass hv).2,(Critical.lower hk v n).2,n 0,n 1,
      mul_nonneg (Critical.coeff hk).2.1.le (n 2),r]
  have a := (Critical.coeff hk).2.2.2
  apply ne_of_gt _ d
  rcases hm.eq_or_lt with z|z
  · subst m
    rw [zero_mul,add_zero]
    exact mul_pos (mul_pos a (Critical.Core.adp hk he h v hv (hw rfl v hv))) pos
  exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg a.le (n 0)) pos.le)
    (mul_pos z (sub_pos.mpr e))

#print axioms barrier
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
