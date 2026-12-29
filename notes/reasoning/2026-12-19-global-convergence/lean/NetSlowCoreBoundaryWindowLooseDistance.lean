import NetSlowCoreBoundaryWindowLooseSize
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace Loose
open Excess
variable {q e M : ℝ} {w : Six}

set_option maxHeartbeats 1200000 in
theorem distance (box : Bounds S v w M) (hu : u ∈ S)
    (tv : envzCons v = ![E,R]) (tu : envzCons u = ![E,R])
    (hh : |u 7-v 7| ≤ 7*M)
    {δ a b g n : ℝ} (d : δ ∈ Icc 0 2) (p : a ∈ Icc 0 1) (q : b ∈ Icc 0 1)
    (t : g ∈ Icc 0 1) (s : n ∈ Icc 0 (1/20)) (dd : δ ≤ 21/20) (ba : b ≤ a) :
    |form δ a b g n u-form δ a b g n v+coord (u-v) 2| ≤ 34*M := by
  have h := output tv tu
  have eq : form δ a b g n u-form δ a b g n v+coord (u-v) 2 =
      -δ*(u 7-v 7)+(a-b)*coord (u-v) 1+b*coord (u-v) 0+
      g*coord (u-v) 5-n*coord (u-v) 4 := by
    simp [coord,form] at h ⊢
    linarith only [h]
  let L := 25*M-|coord (u-v) 5|
  have f : |coord (u-v) 1| ≤ L := by
    unfold L
    linarith only [box.limits _ hu 1,box.limits _ hu 5,
      mul_le_mul_of_nonneg_left box.sum1 box.pos.le]
  have r : |coord (u-v) 0| ≤ L := by
    unfold L
    linarith only [box.limits _ hu 0,box.limits _ hu 5,
      mul_le_mul_of_nonneg_left box.sum0 box.pos.le]
  have e := abs_le.mp (scaled (sub_nonneg.mpr ba) le_rfl f)
  have j := abs_le.mp (scaled q.1 le_rfl r)
  have x := abs_le.mp (scaled s.1 s.2 (box.small hu box.fifth))
  have y := abs_le.mp (scaled t.1 t.2 (le_refl |coord (u-v) 5|))
  have l := abs_le.mp (scaled d.1 dd hh)
  have bnd : a*L ≤ L := by simpa using mul_le_mul_of_nonneg_right p.2 ((abs_nonneg _).trans r)
  have el : L+|coord (u-v) 5| = 25*M := by unfold L; ring
  rw [eq,abs_le]
  constructor <;> linarith only [l,e,j,y,x,bnd,el,box.pos]

end Loose

end Window
end Rim
#print axioms Rim.Window.Loose.distance
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
