import VariationTransfer
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory

namespace Binding

def probes (k : Nine.Rates) : Set Species := {P k,Q k,W k}

theorem dissipate (hk : ∀ i, 0 < k i) {u : Bundle} (pos : ∀ i, 0 < u.1 i)
    (tr : u.2 (C-U) = 0) (link : action k m E R u (Z-U) = 0)
    {v : Species} (hv : v ∈ probes k) (mx : ∀ w ∈ probes k, (u.2 w)^2 ≤ (u.2 v)^2) :
    u.2 v * action k m E R u v ≤ 0 := by
  obtain ⟨p,q,r⟩ := rows hk (pos 0) tr link
  have bound (w) (hw : w ∈ probes k) : u.2 v * (u.2 w-u.2 v) ≤ 0 := by
    nlinarith [mx w hw,sq_nonneg (u.2 w-u.2 v)]
  have a := bound (P k) (by simp [probes])
  have b := bound (Q k) (by simp [probes])
  have c := bound (W k) (by simp [probes])
  rcases hv with h|h|h <;> change v = _ at h <;> subst v
  · rw [p]
    have nn := mul_nonneg (hk 1).le (add_nonneg zero_le_one (div_nonneg (pos 6).le (pos 0).le))
    linarith [mul_nonpos_of_nonneg_of_nonpos nn b,
      mul_nonneg (hk 0).le (sq_nonneg (u.2 (P k)))]
  · rw [q]
    linarith [mul_nonpos_of_nonneg_of_nonpos (hk 2).le a,
      mul_nonpos_of_nonneg_of_nonpos (hk 3).le c]
  rw [r]
  linarith [mul_nonpos_of_nonneg_of_nonpos (hk 4).le b]

#print axioms dissipate
end Binding
end
end GlobalEnvZ.Variation
