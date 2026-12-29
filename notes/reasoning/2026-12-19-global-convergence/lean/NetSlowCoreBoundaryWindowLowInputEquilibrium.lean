import NetSlowCoreBoundaryWindowLowInputPool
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

theorem flux (d : Assumptions k m E R η S v) :
    k 7*v 5 ≤ k 4*v 2 ∧ (k 10+m)*v 7 ≤ k 4*v 2 ∧ k 4*v 2 ≤ input k*E := by
  have n := d.ref.hp.1
  have a := d.ref.hp.2 2
  have b := d.ref.hp.2 3
  have c := d.ref.hp.2 5
  have e := d.ref.hp.2 6
  have f := d.ref.hp.2 7
  have te : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun d.ref.tv 0
  simp [envz_field] at a b c e f
  have p (i) := mul_nonneg d.hm (n i).le
  have l : k 7*v 5 ≤ k 4*v 2 := by linarith only [b,c,p 3,p 5]
  refine ⟨l,by linarith only [l,e,f,p 6],?_⟩
  apply input_bound d.hk
  linarith only [a,p 2,mul_pos (d.hk 3) (n 2),mul_le_mul_of_nonneg_left
    (show v 1 ≤ E by linarith only [te,n 0,n 2,n 3,n 5,n 7]) (d.hk 2).le]

theorem spare (d : Assumptions k m E R η S v) (g : Gap k E R ε) :
    ε*E/2 ≤ v 4 := by
  have hk := d.hk
  have r := d.ref
  have hm := d.hm
  have ep := g.pos
  have n := r.hp.1
  have te : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun r.tv 0
  have tr : v 4+v 5+v 6+v 7 = R := congrFun r.tv 1
  obtain ⟨j,h,lo⟩ := flux d
  have c : 100*v 5 ≤ ε*E := by
    apply le_of_mul_le_mul_left _ (hk 7)
    linarith only [j,lo,mul_le_mul_of_nonneg_right g.transfer d.he.le]
  have o : 100*v 7 ≤ ε*E := by
    apply le_of_mul_le_mul_left _ (hk 10)
    linarith only [h,lo,mul_nonneg hm (n 7).le,mul_le_mul_of_nonneg_right g.hydro d.he.le]
  have le₂ : Growth.Y k + ε*E ≤ R := by linarith only [g.room,mul_pos ep (Growth.Y_pos hk)]
  have lim := g.gain
  have le₀ := mul_le_mul_of_nonneg_left (show v 0+v 7 ≤ E by
    linarith only [te,n 1,n 2,n 3,n 5]) ep.le
  rcases le_or_gt (v 6) (Growth.Y k) with le|gt
  · linarith only [le₂,mul_pos ep d.he,tr,le,c,o,n 0,n 1,n 2,n 3,n 5,n 7]
  have drift := Critical.drift (m := m) (E := E) (R := R) hk v
  rw [show velocity k m E R v = 0 from funext r.hp.2,
    show Critical.W k 0 = 0 by simp [Critical.W]] at drift
  have high : E+R ≤ Critical.W k v := by
    by_contra! lt
    have p := mul_pos (mul_pos (Critical.coeff hk).2.2.2 (n 0)) (sub_pos.mpr gt)
    linarith only [p,drift,mul_nonneg hm (sub_pos.mpr lt).le]
  have tau : τ k ≤ 1 := (div_le_one (add_pos (hk 3) (hk 4))).mpr (by linarith [hk 4])
  have b : β k ≤ 1 := (div_le_one (add_pos (hk 9) (hk 10))).mpr (by linarith [hk 9])
  unfold Critical.W at high
  linarith only [high,le₂,le₀,mul_pos ep d.he,te,o,n 0,n 1,n 2,n 3,n 5,n 7,(Growth.Y_pos hk),
    mul_le_mul_of_nonneg_right tau (n 2).le,mul_le_mul_of_nonneg_right b (n 7).le,
    mul_le_mul_of_nonneg_right lim (add_pos (n 0) (n 7)).le]

set_option maxHeartbeats 1600000 in
theorem output (d : Assumptions k m E R η S v)
    (slow : 2*input k ≤ k 1) (aa : 2*input k*k 0 ≤ η*k 1*k 10)
    (ff : 2*input k ≤ η*k 1) : k 8*v 6 ≤ η*(k 9+k 10+m) := by
  have hk := d.hk
  have n := d.ref.hp.1
  have a := d.ref.hp.2 0
  have b := d.ref.hp.2 2
  have e := d.ref.hp.2 7
  simp [envz_field] at a b e
  have l : m*v 7 ≤ k 4*v 2 := by linarith only [(flux d).2.1,mul_pos (hk 10) (n 7)]
  have z : k 4*v 2 ≤ input k*v 1 := by
    apply input_bound hk
    linarith only [b,mul_nonneg d.hm (n 2).le]
  have u : k 1*v 1 ≤ 2*(k 0+m)*v 0 := by
    linarith only [a,e,l,z,mul_le_mul_of_nonneg_right slow (n 1).le]
  have o : v 7 ≤ η*v 0 := by
    apply le_of_mul_le_mul_left _ (mul_pos (hk 1) (add_pos_of_pos_of_nonneg (hk 10) d.hm))
    have ip : 0 < input k := div_pos (mul_pos (hk 2) (hk 4)) (add_pos (hk 3) (hk 4))
    linarith only [mul_le_mul_of_nonneg_left ((flux d).2.1.trans z) (hk 1).le,
      mul_le_mul_of_nonneg_left u ip.le,mul_le_mul_of_nonneg_right aa (n 0).le,
      mul_le_mul_of_nonneg_right ff (mul_nonneg d.hm (n 0).le)]
  apply le_of_mul_le_mul_right _ (n 0)
  linarith only [e,mul_le_mul_of_nonneg_left o (add_pos_of_pos_of_nonneg (add_pos (hk 9) (hk 10)) d.hm).le]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.output
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
