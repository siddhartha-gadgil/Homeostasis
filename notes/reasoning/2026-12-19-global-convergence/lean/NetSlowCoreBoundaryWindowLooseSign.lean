import NetSlowCoreBoundaryWindowLooseDrift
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

set_option maxHeartbeats 1600000 in
theorem direction (d : Data k m E R q S v) (b : Bounds S v smallW M)
    (slow : 2*(k 5*v 4) ≤ 3*q) (hu : u ∈ S) (i : Bool) (sg : ∀ t : ℝ, |s*t| = |t|)
    (top : 183/10*M ≤ s*row k i (u-v)) :
    0 < s*(u 0-v 0) ∧ s*(k 5*v 4*(u 3-v 3)+k 5*u 3*(u 4-v 4)) ≤ 0 := by
  have scale {x y : ℝ} (h : |x| ≤ y) : -y ≤ s*x ∧ s*x ≤ y :=
    abs_le.mp ((sg _).le.trans h)
  have c := scale (corrected d b slow hu)
  have l := scale (delivered d b slow hu).2.le
  have a := scale (nucleotide d b slow hu).le
  have z := scale (atp d b slow hu).le
  have h := scale (removal d b hu)
  have g := scale (b.small hu b.third.le)
  have p : 27/2*M ≤ s*(-(u 3-v 3)) ∧ 27/2*M ≤ s*(-(u 3-v 3)-(u 5-v 5)) := by
    cases i <;> simp only [row,Pi.sub_apply,Bool.false_eq_true,↓reduceIte] at top <;>
      constructor <;> linarith only [c,l,top,b.pos]
  have t := congrFun (d.core.totals u hu) 0
  have e := congrFun d.ref.tv 0
  simp [envzCons] at t e
  constructor
  · linarith only [p.2,a,z,h,b.pos,congrArg (fun x => s*x) t,congrArg (fun x => s*x) e]
  have y : s*(u 4-v 4) ≤ 100*M := by
    simp [coord] at g
    linarith only [g.2,p.1,b.pos]
  have k1 := mul_pos (d.hk 5) (d.ref.hp.1 4)
  have k2 := mul_nonneg (d.hk 5).le (d.core.nonneg u hu 3)
  linarith only [mul_le_mul_of_nonneg_left y k2,mul_le_mul_of_nonneg_left p.1 k1.le,
    mul_le_mul_of_nonneg_right (ratio_bound d hu) b.pos.le,mul_pos k1 b.pos]

end Loose

end Window
end Rim
#print axioms Rim.Window.Loose.direction
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
