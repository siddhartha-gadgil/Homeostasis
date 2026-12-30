import NetSlowCoreThinLocalSlope
import NetSlowCoreShiftFailure

namespace GlobalEnvZ.Crossing.Net.SlowCore
open Nine Area Set LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical

/-- A small relative pool suffices, with no rate of convergence required. -/
theorem relative_pool {k : Nine.Rates} {E R m d : ℝ} {S : Set Species}
    (hk : ∀ i, 0 < k i) (he : 0 < E) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (one : d ≤ 1) (small : Cut.factor k*d ≤ 1)
    {x : Species} (hx : x ∈ S) (cap : mobile x ≤ d*Growth.Y k) :
    x 6 ≤ 2*Growth.Y k ∧ Cut.total x ≤ 3*Growth.Y k := by
  have yp := Growth.Y_pos hk
  have a := active hk he hm hs hw x hx
  have h := (mul_le_mul_of_nonneg_left cap (Cut.factor_pos hk).le)
  rw [← mul_assoc] at h
  have y : x 6 ≤ 2*Growth.Y k := by
    linarith only [a,h,mul_le_mul_of_nonneg_right small yp.le]
  have n := hs.nonneg x hx
  have b : x 7 ≤ mobile x := by unfold mobile; linarith only [n 0,n 1,n 2]
  unfold Cut.total
  exact ⟨y,by linarith only [y,b,cap,mul_le_mul_of_nonneg_right one yp.le]⟩

#print axioms relative_pool
end GlobalEnvZ.Crossing.Net.SlowCore
