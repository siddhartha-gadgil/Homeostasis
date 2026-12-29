import NetSlowCoreBoundaryWindowLowInputJoint
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace LowInput
open Excess Loose Driven
variable {η M H δ a b g n : ℝ}

variable {ε U : ℝ}

set_option maxHeartbeats 2200000 in
theorem payment (d : Assumptions k m E R η S v) (g : Joint k E R ε) (hu : u ∈ S)
    (eq : test k ε (velocity k m E R u) = 0)
    (bad : test k ε u < E+R-ε*E/100) :
    u 6 ≤ (1+ε/50)*Growth.Y k ∧
    ε/100*(k 7/2*u 5+k 7/(10*(k 6+k 7))*k 5*u 3*u 4) ≤ 2*ratio k*k 0*E := by
  have hk := d.hk
  have n := d.core.nonneg u hu
  have te : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (d.core.totals _ hu) 0
  have r := (Critical.coeff hk).1
  have b := (Critical.coeff hk).2.2.2
  have y := Growth.Y_pos hk
  have low : 0 < E+R-test k ε u-ε/50*ratio k*E := by
    linarith only [bad,mul_le_mul_of_nonneg_left
      (show ratio k ≤ 1/100 by linarith [g.load,g.one]) (mul_pos g.pos d.he).le,mul_pos g.pos d.he]
  have gain : ratio k ≤ 1/5 := by linarith [g.load,g.one]
  have di := Critical.drift (m:=m) (E:=E) (R:=R) hk u
  have cr := Mobile.carry_rate (ε:=1) (m:=m) (E:=E) (R:=R) hk u
  have id : k 8*β k*u 0*(u 6-(1+ε/50)*Growth.Y k)+
      ε/100*(k 7/2*u 5+k 7/(10*(k 6+k 7))*k 5*u 3*u 4)+
      m*(E+R-test k ε u-ε/50*ratio k*E) ≤ 0 := by
    unfold test at eq ⊢
    linarith only [eq,di,congrArg (fun x => ε*x) cr,
      congrArg (fun x => ε*u 0*x) (identity_rate hk),
      mul_le_mul_of_nonneg_left gain (mul_nonneg (mul_pos g.pos (hk 7)).le (n 5)),
      mul_nonneg (mul_pos g.pos (hk 4)).le (n 2),
      mul_nonneg (mul_pos (mul_pos g.pos r) (hk 4)).le (n 2)]
  have j := div_pos (hk 7) (mul_pos (show (0:ℝ)<10 by norm_num) (add_pos (hk 6) (hk 7)))
  have cost := mul_nonneg (div_pos g.pos (by norm_num : (0:ℝ)<100)).le
    (add_nonneg (mul_nonneg (half_pos (hk 7)).le (n 5))
      (mul_nonneg (mul_nonneg (mul_pos j (hk 5)).le (n 3)) (n 4)))
  constructor
  · by_contra! high
    rcases d.hm.eq_or_lt with h|h
    · subst m
      have a := Core.adp hk d.he d.core u hu (d.stock rfl u hu)
      linarith only [id,cost,mul_pos (mul_pos b a) (sub_pos.mpr high)]
    linarith only [id,cost,mul_pos h low,
      mul_nonneg (mul_nonneg b.le (n 0)) (sub_nonneg.mpr high.le)]
  have le : u 0 ≤ E := by linarith only [te,n 1,n 2,n 3,n 5,n 7]
  linarith only [id,mul_nonneg d.hm low.le,
    mul_nonneg (mul_nonneg b.le (n 0)) (n 6),
    mul_le_mul_of_nonneg_right g.one (mul_nonneg (mul_pos b y).le (n 0)),
    mul_le_mul_of_nonneg_left le (mul_pos b y).le,
    congrArg (fun x => E*x) (identity_rate hk),mul_pos (mul_pos b y) d.he]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.payment
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
