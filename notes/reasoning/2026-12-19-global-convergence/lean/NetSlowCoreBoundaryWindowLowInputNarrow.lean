import NetSlowCoreBoundaryWindowLowInputCost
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



theorem tilted_error (d : Assumptions k m E R η S v) (g : Narrow k E R ε) (hu : u ∈ S) :
    |tilted k ε u-(E+u 4-u 3-(1-τ k)*u 2)| ≤ ε*E/10 := by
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
  unfold tilted Critical.W
  rw [abs_le]
  constructor <;> linarith only [te,mul_nonneg g.pos.le (n 0),mul_nonneg g.pos.le cap.1,
    mul_le_mul_of_nonneg_left cap.2 g.pos.le,mul_nonneg (mul_pos g.pos b).le (n 7),
    mul_le_mul_of_nonneg_right beta (mul_nonneg g.pos.le (n 7)),
    mul_nonneg r.le (add_nonneg (n 0) (n 7)),mul_pos g.pos d.he,
    mul_le_mul_of_nonneg_right g.load (add_nonneg (n 0) (n 7)),
    mul_le_mul_of_nonneg_left (show u 0+u 7 ≤ E by linarith only [te,n 1,n 2,n 3,n 5]) g.pos.le]

set_option maxHeartbeats 2000000 in
theorem tilted_floor (d : Assumptions k m E R η S v) (g : Narrow k E R ε) (hu : u ∈ S) :
    ∃ w ∈ S, 7/10*ε*E+u 3 ≤ u 4+(1-τ k)*(w 2-u 2) := by
  obtain ⟨w,hw,eq,low⟩ := tilted_peak (ε:=ε) d hu
  refine ⟨w,hw,?_⟩
  have hk := d.hk
  have n := d.core.nonneg w hw
  have ep := g.pos
  have p := mul_pos ep d.he
  have tau : τ k ≤ 1 := (div_le_one (add_pos (hk 3) (hk 4))).mpr (by linarith [hk 4])
  have room : ε*E ≤ R := by
    apply le_of_mul_le_mul_left _ ep
    linarith only [g.room,Growth.Y_pos hk]
  rcases le_or_gt (E+R-ε*E/100) (tilted k ε w) with good|bad
  · linarith only [low,good,abs_le.mp (tilted_error d g hu),p,room,
      Growth.Y_pos hk,mul_pos ep (Growth.Y_pos hk),mul_le_mul_of_nonneg_right tau (n 2)]
  obtain ⟨yy,h,cost⟩ := tilted_cost d g hw eq bad
  have room' : w 6+ε*E ≤ R := by
    apply le_of_mul_le_mul_left _ ep
    linarith only [g.room,yy]
  have tr : w 4+w 5+w 6+w 7 = R := congrFun (d.core.totals _ hw) 1
  have j := add_pos (hk 6) (hk 7)
  have r := div_pos (hk 7) (mul_pos (show (0:ℝ)<10 by norm_num) j)
  have c : 50*w 5 ≤ ε*E := by
    apply le_of_mul_le_mul_left _ (mul_pos ep (hk 7))
    linarith only [cost,mul_le_mul_of_nonneg_right g.bound d.he.le,
      mul_nonneg (mul_nonneg (mul_pos (mul_pos ep r) (hk 5)).le (n 3)) (n 4)]
  have a : ε*E/2 ≤ w 4 := by linarith only [room',tr,h,c,p]
  have z : 100*w 3 ≤ ε*E := by
    apply le_of_mul_le_mul_left _ (mul_pos (mul_pos (mul_pos (sq_pos_of_pos ep) (hk 7)) (hk 5)) d.he)
    have paid : ε/100*(k 7/(10*(k 6+k 7))*k 5*w 3*(ε*E/2)) ≤ 2*ratio k*k 0*E := by
      linarith only [cost,mul_nonneg (mul_pos ep (hk 7)).le (n 5),
        mul_le_mul_of_nonneg_left a (mul_nonneg (mul_pos (mul_pos ep r) (hk 5)).le (n 3))]
    have id := div_mul_cancel₀ (k 7) (mul_pos (show (0:ℝ)<10 by norm_num) j).ne'
    linarith only [mul_le_mul_of_nonneg_right paid j.le,mul_le_mul_of_nonneg_right g.loss d.he.le,
      congrArg (fun t => t*ε^2*k 5*w 3*E) id]
  linarith only [low,abs_le.mp (tilted_error d g hu),abs_le.mp (tilted_error d g hw),
    p,room',tr,h,c,z]



theorem narrow_reserve (d : Assumptions k m E R η S v) (g : Gap k E R ε)
    (j : Narrow k E R ε) (z : Species) (hz : z ∈ S)
    (top : ∀ x ∈ S, x 3+(1-weight k ε)*x 5 ≤ z 3+(1-weight k ε)*z 5)
    (l : 100*z 5 ≤ 2*ε*E) : ε*E/2 ≤ z 4 := by
  obtain ⟨w,hw,b⟩ := tilted_floor d j hz
  have p := mul_pos j.pos d.he
  have cap (x) (hx : x ∈ S) : x 3+x 5 ≤ z 3+z 5+ε*E/10 := by
    have n := d.core.nonneg _ hx
    have te : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun (d.core.totals _ hx) 0
    linarith only [top _ hx,mul_nonneg (weights d.hk g).1.le (d.core.nonneg _ hz 5),
      mul_le_mul_of_nonneg_right (weights d.hk g).2 (n 5),
      mul_le_mul_of_nonneg_left (show x 5 ≤ E by linarith only [te,n 0,n 1,n 2,n 3,n 7]) j.pos.le]
  have t := offset_excursion d j.pos j.capture j.weak hw hz cap
  have tau : τ k ≤ 1 := (div_le_one (add_pos (d.hk 3) (d.hk 4))).mpr (by linarith [d.hk 4])
  rcases le_total (w 2) (z 2) with low|high
  · linarith only [b,p,d.core.nonneg _ hz 3,mul_nonneg (sub_nonneg.mpr tau) (sub_nonneg.mpr low)]
  linarith only [b,p,l,t,mul_nonneg (Critical.coeff d.hk).2.1.le (sub_nonneg.mpr high)]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.narrow_reserve
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
