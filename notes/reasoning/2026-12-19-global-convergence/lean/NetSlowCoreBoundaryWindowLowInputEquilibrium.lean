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
    k 7*v 5 ≤ k 4*v 2 ∧ (k 10+m)*v 7 ≤ k 4*v 2 ∧ k 4*v 2 ≤ k 2*E := by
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
    (slow : 2*k 2 ≤ k 1) (aa : 2*k 2*k 0 ≤ η*k 1*k 10)
    (ff : 2*k 2*k 4 ≤ η*k 1*k 10) : k 8*v 6 ≤ η*(k 9+k 10) := by
  have hk := d.hk
  have n := d.ref.hp.1
  have a := d.ref.hp.2 0
  have b := d.ref.hp.2 2
  have e := d.ref.hp.2 7
  simp [envz_field] at a b e
  have l : m*v 7 ≤ k 4*v 2 := by linarith only [(flux d).2.1,mul_pos (hk 10) (n 7)]
  have u : k 1*v 1 ≤ 2*(k 0+m)*v 0 := by
    linarith only [a,e,l,b,mul_le_mul_of_nonneg_right slow (n 1).le,
      mul_pos (hk 3) (n 2),mul_nonneg d.hm (n 2).le]
  have f : k 4*v 2 ≤ η*k 10*v 0 := by
    apply le_of_mul_le_mul_left _ (mul_pos (hk 1)
      (add_pos_of_pos_of_nonneg (add_pos (hk 3) (hk 4)) d.hm))
    linarith only [congrArg (fun t => k 1*k 4*t) b,
      mul_le_mul_of_nonneg_left u (mul_pos (hk 2) (hk 4)).le,
      mul_le_mul_of_nonneg_right aa (mul_pos (hk 4) (n 0)).le,
      mul_le_mul_of_nonneg_right ff (mul_nonneg d.hm (n 0).le),
      mul_pos (mul_pos (mul_pos d.ep (hk 1)) (hk 10)) (mul_pos (hk 3) (n 0))]
  have o : v 7 ≤ η*v 0 := by
    apply le_of_mul_le_mul_left _ (hk 10)
    linarith only [(flux d).2.1,f,mul_nonneg d.hm (n 7).le]
  apply le_of_mul_le_mul_right _ (n 0)
  linarith only [e,(flux d).2.1,f,mul_le_mul_of_nonneg_left o (hk 9).le]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.output
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
