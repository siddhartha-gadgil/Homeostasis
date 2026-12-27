import NetCoupled
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Coupled

variable {q : Coeff} {l o r y : ℝ}

set_option maxHeartbeats 2000000 in
theorem region (hr : 0 ≤ r) (hy : 0 ≤ y) (le : r+y ≤ 800)
    (a : valid q l m o 0 0) (b : valid q l m o 800 0) (c : valid q l m o 0 800) :
    valid q l m o r y := by
  intro X Y U C H W
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 800 by norm_num)
  apply (add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr le) (a X Y U C H W))
    (mul_nonneg hr (b X Y U C H W))) (mul_nonneg hy (c X Y U C H W))).trans
  apply le_of_eq
  unfold diss work
  ring

set_option maxHeartbeats 2000000 in
theorem ray (hm : 0 < m) (ho : 80*m ≤ o)
    (a : valid q l 1 80 r y) (b : valid q l 0 1 r y) : valid q l m o r y := by
  intro X Y U C H W
  apply (add_nonneg (mul_nonneg hm.le (a X Y U C H W))
    (mul_nonneg (sub_nonneg.mpr ho) (b X Y U C H W))).trans
  apply le_of_eq
  unfold diss work
  ring

def blend (l : ℝ) : Coeff :=
  ⟨(1-l)*low.a+l*high.a,
    (1-l)*low.b+l*high.b,
    (1-l)*low.d+l*high.d,
    (1-l)*low.e+l*high.e,
    (1-l)*low.f+l*high.f,
    (1-l)*low.g+l*high.g,
    (1-l)*low.h+l*high.h,
    (1-l)*low.i+l*high.i,
    (1-l)*low.j+l*high.j,
    (1-l)*low.w+l*high.w⟩

set_option maxHeartbeats 3000000 in
theorem all_corners (hr : 0 ≤ r) (hy : 0 ≤ y) (le : r+y ≤ 800)
    (hm : 0 < m) (ho : 80*m ≤ o) (hl : l ∈ Icc (0:ℝ) 1) :
    valid (blend l) l m o r y := by
  have a := ray hm ho (region hr hy le corner3 corner4 corner5)
    (region hr hy le corner0 corner1 corner2)
  have b := ray hm ho (region hr hy le corner9 corner10 corner11)
    (region hr hy le corner6 corner7 corner8)
  intro X Y U C H W
  apply (add_nonneg (mul_nonneg (sub_nonneg.mpr hl.2) (a X Y U C H W))
    (mul_nonneg hl.1 (b X Y U C H W))).trans
  apply le_of_eq
  unfold diss work blend
  ring

#print axioms all_corners
end Coupled
end
end GlobalEnvZ.Crossing.Net
