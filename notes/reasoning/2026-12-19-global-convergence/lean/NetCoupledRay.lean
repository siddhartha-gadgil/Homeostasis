import NetCoupled
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Coupled

variable {q : Coeff} {l o D I N r y : ℝ}

set_option maxHeartbeats 5500000 in
theorem region (hr : 0 ≤ r) (hy : 0 ≤ y) (le : r+y ≤ 800)
    (a : valid q l m o D I N 0 0) (b : valid q l m o D I N 800 0) (c : valid q l m o D I N 0 800) :
    valid q l m o D I N r y := by
  intro X Y U C H W
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 800 by norm_num)
  apply (add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr le) (a X Y U C H W))
    (mul_nonneg hr (b X Y U C H W))) (mul_nonneg hy (c X Y U C H W))).trans
  apply le_of_eq
  unfold diss work
  ring

set_option maxHeartbeats 5500000 in
theorem ray (ho : 80*m ≤ o)
    (hd : 0 < D) (hi : 0 < I) (hn : 0 < N) (cap : D+I+N ≤ 12*m)
    (a : valid q l 1 80 0 0 0 r y) (b : valid q l 1 80 12 0 0 r y)
    (c : valid q l 1 80 0 12 0 r y) (d : valid q l 1 80 0 0 12 r y)
    (e : valid q l 0 1 0 0 0 r y) : valid q l m o D I N r y := by
  intro X Y U C H W
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 12 by norm_num)
  apply (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (sub_nonneg.mpr cap) (a X Y U C H W))
    (mul_nonneg hd.le (b X Y U C H W))) (mul_nonneg hi.le (c X Y U C H W)))
    (mul_nonneg hn.le (d X Y U C H W)))
    (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 12 by norm_num) (sub_nonneg.mpr ho))
      (e X Y U C H W))).trans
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
    (1-l)*low.w+l*high.w,
    (1-l)*low.t+l*high.t,
    (1-l)*low.u+l*high.u,
    (1-l)*low.v+l*high.v,
    (1-l)*low.n+l*high.n,
    (1-l)*low.s+l*high.s⟩

set_option maxHeartbeats 5500000 in
theorem all_corners (hr : 0 ≤ r) (hy : 0 ≤ y) (le : r+y ≤ 800)
    (ho : 80*m ≤ o)
    (hd : 0 < D) (hi : 0 < I) (hn : 0 < N) (cap : D+I+N ≤ 12*m) (hl : l ∈ Icc (0:ℝ) 1) :
    valid (blend l) l m o D I N r y := by
  have a := ray ho hd hi hn cap
    (region hr hy le corner3 corner7 corner11)
    (region hr hy le corner4 corner8 corner12)
    (region hr hy le corner5 corner9 corner13)
    (region hr hy le corner6 corner10 corner14)
    (region hr hy le corner0 corner1 corner2)
  have b := ray ho hd hi hn cap
    (region hr hy le corner18 corner22 corner26)
    (region hr hy le corner19 corner23 corner27)
    (region hr hy le corner20 corner24 corner28)
    (region hr hy le corner21 corner25 corner29)
    (region hr hy le corner15 corner16 corner17)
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
