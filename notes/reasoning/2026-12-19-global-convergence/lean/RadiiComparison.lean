import RadiiGlobal
import ExchangeGlobal
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d L : ℝ} {x p : Species} {S : Set Species}

theorem bottleneck (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (h : 2*(k 0+k 1)*max (k 10) (min (delivery k m) (k 7)) ≤ m^2)
    (he : 0 < E) (hr : 0 < R) : Robust.good (k,m,E,R) := by
  let L := max (k 10) (min (delivery k m) (k 7))
  have f := delivery_pos hk hm
  have j := hk 7
  have o := hk 10
  have a : firstRate k m ≤ L := by
    unfold firstRate serial
    apply max_le
    · apply le_trans _ (le_max_right _ _)
      apply le_min
      · rw [div_le_iff₀ (by positivity)]
        linarith only [sq_nonneg (delivery k m),mul_pos f hm]
      rw [div_le_iff₀ (by positivity)]
      linarith only [sq_nonneg (k 7),mul_pos j hm]
    apply le_trans _ (le_max_left _ _)
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_pos o hm]
  have b : secondRate k m ≤ L :=
    max_le (le_max_left _ _) ((sub_le_self _ hm.le).trans a)
  apply all_totals hk hm _ he hr
  change 2*(k 0+k 1)*L ≤ m^2 at h
  linarith only [h,mul_le_mul_of_nonneg_left a (hk 1).le,mul_le_mul_of_nonneg_left b (hk 0).le]

theorem separation (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (adp : 20*(k 0+k 1) ≤ m) (o : k 10 = 10*m)
    (slow : delivery k m ≤ 10*m ∨ k 7 ≤ 10*m) (he : 0 < E) (hr : 0 < R) :
    Robust.good (k,m,E,R) ∧ (∀ t, ¬ Width.Test k m t) ∧ (∀ t, ¬ Exchange.Bound k m t) := by
  refine ⟨bottleneck hk hm ?_ he hr,?_,?_⟩
  · rw [max_eq_left (o ▸ min_le_iff.mpr slow : min (delivery k m) (k 7) ≤ k 10),o]
    linarith only [mul_le_mul_of_nonneg_right adp hm.le]
  · intro t h
    have p := le_trans (add_le_add le_rfl (le_max_left _ _)) h.last
    unfold extra at p
    linarith only [p,adp,o,mul_pos h.weight (add_pos (hk 0) (hk 1)),hm]
  intro t h
  have u : k 10/Exchange.g t ≤ m :=
    le_trans (le_max_left _ _) (le_trans (le_add_of_nonneg_right (le_max_right _ _)) h.nine)
  have l := (div_le_iff₀ h.gap).mp u
  unfold Exchange.g at l
  linarith only [l,mul_nonneg hm.le h.nn,o,hm]

#print axioms bottleneck
#print axioms separation
end
end GlobalEnvZ.Width.Radii
