import NetSlowCoreBoundaryWindowLowInputPayment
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

theorem test_error (d : Assumptions k m E R η S v) (g : Joint k E R ε) (hu : u ∈ S) :
    |test k ε u-(E+u 4-u 3-(1-τ k)*u 2)| ≤ ε*E/10 := by
  have hk := d.hk
  have n := d.core.nonneg u hu
  have te : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (d.core.totals _ hu) 0
  obtain ⟨r,t,b,_⟩ := Critical.coeff hk
  have tau : τ k ≤ 1 := (div_le_one (add_pos (hk 3) (hk 4))).mpr (by linarith [hk 4])
  have beta : β k ≤ 1 := (div_le_one (add_pos (hk 9) (hk 10))).mpr (by linarith [hk 9])
  have j := div_pos (hk 7) (mul_pos (show (0:ℝ)<10 by norm_num) (add_pos (hk 6) (hk 7)))
  have l : k 7/(10*(k 6+k 7)) ≤ 1 := (div_le_one
    (mul_pos (by norm_num) (add_pos (hk 6) (hk 7)))).mpr (by linarith [hk 6,hk 7])
  have cap : 0 ≤ Mobile.carry k 1 u ∧ Mobile.carry k 1 u ≤ 3*E := by
    unfold Mobile.carry
    have p : ratio k ≤ 1/100 := by linarith [g.load,g.one]
    constructor <;> linarith only [te,n 0,n 1,n 2,n 3,n 5,n 7,mul_nonneg j.le (n 5),
      mul_le_mul_of_nonneg_right l (n 5),mul_nonneg t.le (n 2),mul_le_mul_of_nonneg_right tau (n 2),
      mul_nonneg r.le (n 2),mul_nonneg r.le (n 1),mul_le_mul_of_nonneg_right p (n 2),
      mul_le_mul_of_nonneg_right p (n 1)]
  unfold test Critical.W
  rw [abs_le]
  constructor <;> linarith only [te,light d g hu,mul_nonneg g.pos.le cap.1,
    mul_le_mul_of_nonneg_left cap.2 g.pos.le,mul_nonneg b.le (n 7),mul_le_mul_of_nonneg_right beta (n 7),
    mul_nonneg r.le (add_nonneg (n 0) (n 7)),mul_pos g.pos d.he,
    mul_le_mul_of_nonneg_right g.load (add_nonneg (n 0) (n 7)),
    mul_le_mul_of_nonneg_left (show u 0+u 7 ≤ E by linarith only [te,n 1,n 2,n 3,n 5]) g.pos.le]

set_option maxHeartbeats 2000000 in
theorem test_floor (d : Assumptions k m E R η S v) (g : Joint k E R ε) (hu : u ∈ S) :
    ∃ w ∈ S, 7/10*ε*E+u 3 ≤ u 4+(1-τ k)*(w 2-u 2) := by
  obtain ⟨w,hw,eq,low⟩ := test_peak (ε:=ε) d hu
  refine ⟨w,hw,?_⟩
  have hk := d.hk
  have n := d.core.nonneg w hw
  have ep := g.pos
  have p := mul_pos ep d.he
  have tau : τ k ≤ 1 := (div_le_one (add_pos (hk 3) (hk 4))).mpr (by linarith [hk 4])
  rcases le_or_gt (E+R-ε*E/100) (test k ε w) with good|bad
  · linarith only [low,good,abs_le.mp (test_error d g hu),p,g.room,
      Growth.Y_pos hk,mul_pos ep (Growth.Y_pos hk),mul_le_mul_of_nonneg_right tau (n 2)]
  obtain ⟨y,cost⟩ := payment d g hw eq bad
  have tr : w 4+w 5+w 6+w 7 = R := congrFun (d.core.totals _ hw) 1
  have j := add_pos (hk 6) (hk 7)
  have r := div_pos (hk 7) (mul_pos (show (0:ℝ)<10 by norm_num) j)
  have c : 50*w 5 ≤ ε*E := by
    apply le_of_mul_le_mul_left _ (mul_pos ep (hk 7))
    linarith only [cost,mul_le_mul_of_nonneg_right g.bound d.he.le,
      mul_nonneg (mul_nonneg (mul_pos (mul_pos ep r) (hk 5)).le (n 3)) (n 4)]
  have a : ε*E/2 ≤ w 4 := by linarith only [g.room,y,tr,light d g hw,c,p]
  have z : 100*w 3 ≤ ε*E := by
    apply le_of_mul_le_mul_left _ (mul_pos (mul_pos (mul_pos (sq_pos_of_pos ep) (hk 7)) (hk 5)) d.he)
    have paid : ε/100*(k 7/(10*(k 6+k 7))*k 5*w 3*(ε*E/2)) ≤ 2*ratio k*k 0*E := by
      linarith only [cost,mul_nonneg (mul_pos ep (hk 7)).le (n 5),
        mul_le_mul_of_nonneg_left a (mul_nonneg (mul_pos (mul_pos ep r) (hk 5)).le (n 3))]
    have id := div_mul_cancel₀ (k 7) (mul_pos (show (0:ℝ)<10 by norm_num) j).ne'
    linarith only [mul_le_mul_of_nonneg_right paid j.le,mul_le_mul_of_nonneg_right g.loss d.he.le,
      congrArg (fun t => t*ε^2*k 5*w 3*E) id]
  linarith only [low,abs_le.mp (test_error d g hu),abs_le.mp (test_error d g hw),
    p,g.room,y,tr,light d g hw,c,z]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.test_floor
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
