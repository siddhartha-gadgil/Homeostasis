import NetThreshold
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


namespace Fixed

def slowForm (r y X Y U C H : ℝ) :=
  (112+32*y)*H^2+23580*X^2+(17950+200*r)*C^2+9900*U^2+12150*Y^2-
  (1800+32*y)*X*H-15750*X*Y-11700*Y*C-(9750-200*r)*U*C-9915*U*Y

theorem slow_corner {r y : ℝ} (hr : r = 0 ∨ r = 300) (hy : y = 0 ∨ y = 160)
    (X Y U C H : ℝ) : 0 ≤ slowForm r y X Y U C H := by
  have t : Pivots (112+32*y) 23580 (17950+200*r) 9900 12150
      (1800+32*y) 15750 11700 (9750-200*r) 9915 := by
    rcases hr with rfl|rfl <;> rcases hy with rfl|rfl <;> norm_num [Pivots]
  exact five t X Y U C H

theorem slow_box {r y : ℝ} (lr : 0 ≤ r) (ur : r ≤ 300) (ly : 0 ≤ y) (uy : y ≤ 160)
    (X Y U C H : ℝ) : 0 ≤ slowForm r y X Y U C H := by
  have row (s : ℝ) (hs : s = 0 ∨ s = 160) : 0 ≤ slowForm r s X Y U C H := by
    have l := mul_nonneg (sub_nonneg.mpr ur) (slow_corner (Or.inl rfl) hs X Y U C H)
    have t := mul_nonneg lr (slow_corner (Or.inr rfl) hs X Y U C H)
    unfold slowForm at l t ⊢
    linarith only [l,t]
  have l := mul_nonneg (sub_nonneg.mpr uy) (row 0 (Or.inl rfl))
  have t := mul_nonneg ly (row 160 (Or.inr rfl))
  unfold slowForm at l t ⊢
  linarith only [l,t]

theorem cross {s t : ℝ} (ls : -130 ≤ s) (us : s ≤ 130) (lt : -10 ≤ t) (ut : t ≤ 10)
    (P C H : ℝ) : s*P*C+t*P*H ≤ 13/16*P^2+8450*C^2+80*H^2 := by
  have sc : s*P*C ≤ 1/2*P^2+8450*C^2 := by
    linarith only [sq_nonneg (P-s*C),mul_nonneg (mul_nonneg
      (sub_nonneg.mpr us) (sub_nonneg.mpr ls)) (sq_nonneg C)]
  linarith only [sc,sq_nonneg (5*P-8*t*H),mul_nonneg (mul_nonneg
    (sub_nonneg.mpr ut) (sub_nonneg.mpr lt)) (sq_nonneg H)]

end Fixed
#print axioms Fixed.slow_box
end
end GlobalEnvZ.Crossing.Net
