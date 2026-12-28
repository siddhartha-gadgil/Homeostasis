import NetSlowCoreBoundaryWideAffine
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
open LeanTheory.CRN Matrix Growth.Jacobian
namespace Wide

private theorem mode_test {J : Robust.Form} (m : OneMode metric J)
    {f v : Species} (hf : tangent f) (hv : tangent v) (o : polar metric f v = 0)
    {x y : ℝ} (ex : Robust.rate metric J f = x) (ey : Robust.rate metric J v = y) :
    x * quad metric v + quad metric f * y < 0 := by
  rw [← ex,← ey]
  exact (one_mode metric definite m f hf).test v hv o

theorem slope_box {C A D Y : ℝ} (hc : C ∈ Icc 2 4) (ha : A ∈ Icc 0 2)
    (hd : D ∈ Icc 0 2) (hy : Y ∈ Icc 0 11)
    {f v : Species} (hf : tangent f) (hv : tangent v) (o : polar metric f v = 0) :
    slope C A D Y f v < 0 := by
  apply along (fun i => slope i A D Y f v) (by norm_num) hc.1 hc.2
  · intro u
    simpa only [sub_self,mul_zero,add_zero] using slope_mix 2 A D Y 4 A D Y u f v
  intro c lc
  apply along (fun i => slope c i D Y f v) (by norm_num) ha.1 ha.2
  · intro u
    simpa only [sub_self,mul_zero,add_zero] using slope_mix c 0 D Y c 2 D Y u f v
  intro a la
  apply along (fun i => slope c a i Y f v) (by norm_num) hd.1 hd.2
  · intro u
    simpa only [sub_self,mul_zero,add_zero] using slope_mix c a 0 Y c a 2 Y u f v
  intro d ld
  apply along (fun i => slope c a d i f v) (by norm_num) hy.1 hy.2
  · intro u
    simpa only [sub_self,mul_zero,add_zero] using slope_mix c a d 0 c a d 11 u f v
  intro y ly
  exact mode_test (vertices lc la ld ly) hf hv o
    (base_rate c a d y f hf) (base_rate c a d y v hv)

theorem box_planes {C b K : ℝ} (hc : C ∈ Icc 2 4) (hm : 0 ≤ m)
    (ha : K*x 0 ∈ Icc 0 2) (hd : b*x 3 ∈ Icc 0 2)
    (hy : K*x 6 ∈ Icc 0 11) (hr : 0 ≤ b*x 4) :
    x ∈ regionP metric (rates C b K) m := by
  apply region_mono metric definite hm
  intro f hf
  constructor
  intro v hv o
  have t := slope_box hc ha hd hy hf hv o
  unfold slope flux at t
  rw [planeSlope,rate_eq _ _ _ _ f hf,rate_eq _ _ _ _ v hv]
  have n (w : Species) : 0 ≤ 234*(b*x 4)*w 3^2 :=
    mul_nonneg (mul_nonneg (by norm_num) hr) (sq_nonneg _)
  exact lt_of_le_of_lt (add_le_add
    (mul_le_mul_of_nonneg_right (sub_le_self _ (n f)) (definite _ hv).le)
    (mul_le_mul_of_nonneg_left (sub_le_self _ (n v)) (definite _ hf).le)) t

end Wide
end Rim
#print axioms Rim.Wide.box_planes
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
