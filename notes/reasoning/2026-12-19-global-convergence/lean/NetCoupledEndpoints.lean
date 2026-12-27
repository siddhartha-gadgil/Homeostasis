import NetCoupledRegion
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Coupled

namespace Wide
open Profile

set_option maxRecDepth 5000
variable {l o D I N r y : ℝ}

set_option maxHeartbeats 4000000 in
theorem linear (p : Species) (l Y U C H W y u c h w : ℝ) :
    (1-l)*work (tune p 0) Y U C H W y u c h w +
    l*work (tune p 1) Y U C H W y u c h w =
    work (tune p l) Y U C H W y u c h w := by
  simp [work,tune,fit,left,blend]
  ring

set_option maxHeartbeats 3000000 in
theorem all_corners (pr : 0 < amount p) (hp : bundle p) (hr : 0 ≤ r) (hy : 0 ≤ y) (le : r+y ≤ amount p)
    (ho : 80*m ≤ o)
    (hd : 0 < D) (hi : 0 < I) (hn : 0 < N) (cap : D+I+N ≤ 12*m) (hl : l ∈ Icc (0:ℝ) 1) :
    ok p l m o D I N r y := by
  obtain ⟨corner0,corner1,corner2,corner3,corner4,corner5,corner6,corner7,corner8,corner9,corner10,corner11,corner12,corner13,corner14,corner15,corner16,corner17,corner18,corner19,corner20,corner21,corner22,corner23,corner24,corner25,corner26,corner27,corner28,corner29⟩ := hp
  have a := ray ho hd hi hn cap
    (region pr hr hy le corner3 corner7 corner11)
    (region pr hr hy le corner4 corner8 corner12)
    (region pr hr hy le corner5 corner9 corner13)
    (region pr hr hy le corner6 corner10 corner14)
    (region pr hr hy le corner0 corner1 corner2)
  have b := ray ho hd hi hn cap
    (region pr hr hy le corner18 corner22 corner26)
    (region pr hr hy le corner19 corner23 corner27)
    (region pr hr hy le corner20 corner24 corner28)
    (region pr hr hy le corner21 corner25 corner29)
    (region pr hr hy le corner15 corner16 corner17)
  intro v
  apply (add_nonneg (mul_nonneg (sub_nonneg.mpr hl.2) (a v))
    (mul_nonneg hl.1 (b v))).trans
  apply le_of_eq
  let u := flow p l m o D I N r y v
  have e := linear p l (v 1) (v 2) (v 3) (v 4) (v 5) (u 1) (u 2) (u 3) (u 4) (u 5)
  simp [cost,bill,flow]
  simp [u,flow] at e
  linear_combination -e

#print axioms all_corners
end Wide
end Coupled
end
end GlobalEnvZ.Crossing.Net
