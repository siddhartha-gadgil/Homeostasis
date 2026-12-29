import NetSlowCoreBoundaryWindowLowInputCeilingGrowth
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

variable {σ : ℝ}

theorem no_face (d : Assumptions k m E R η S v) (q : PairBounds k η M S v)
    (f : Face k m E R η M σ s L S v x) (hv : v 6 ≤ Growth.Y k) (small : σ ≤ 1)
    (bind : k 5*(R+E) ≤ η*(k 6+k 7))
    (first : 52*η < σ^2) (second : 312*η*(E+R)^2 < σ^2*v 4*E) : False := by
  obtain ⟨mp,lb⟩ := face_growth d q f
  have ub := face_ceiling d q f hv small
  have h := d.hk
  have j := mul_pos (div_pos (h 7) (add_pos (h 6) (h 7))) (h 5)
  change 0 < share k*k 5 at j
  have tr : v 4+v 5+v 6+v 7 = R := congrFun d.ref.tv 1
  have n := d.ref.hp.1
  have hr : 0 < R := by linarith only [tr,n 4,n 5,n 6,n 7]
  have pr := add_pos d.he hr
  have p := add_pos (h 6) (h 7)
  have cost : k 5*(E+R) ≤ k 6+k 7 := by
    linarith only [bind,mul_le_mul_of_nonneg_right d.small p.le,p]
  have mlo : m ≤ k 6+k 7 := by
    have b : share k*k 5*(E+R) ≤ k 6+k 7 := by
      linarith only [cost,mul_le_mul_of_nonneg_right (drive_bounds h).2.2.2.2.2 (mul_pos (h 5) pr).le]
    apply le_of_mul_le_mul_right _ d.ep
    linarith only [ub,mul_lt_mul_of_pos_left first mp,mul_le_mul_of_nonneg_right b d.ep.le]
  have t : k 5*v 4 ≤ k 6+k 7 := by
    linarith only [cost,mul_le_mul_of_nonneg_left (show v 4 ≤ E+R by
      linarith only [tr,n 5,n 6,n 7,d.he]) (h 5).le]
  have a : share k*k 5*v 4*E ≤ 6*m*(E+R) := by
    apply le_of_mul_le_mul_right _ p
    have e : share k*(k 6+k 7) = k 7 := div_mul_cancel₀ _ p.ne'
    linarith only [lb,congrArg (fun x => x*k 5*v 4*E) e,
      mul_le_mul_of_nonneg_left t (mul_pos mp pr).le,mul_le_mul_of_nonneg_left mlo (mul_pos mp pr).le]
  linarith only [mul_le_mul_of_nonneg_right a (mul_pos pr d.ep).le,
    mul_le_mul_of_nonneg_right ub (mul_pos (n 4) d.he).le,mul_lt_mul_of_pos_left second mp]

theorem target_cap (d : Assumptions k m E R η S v) (low : η*E ≤ Growth.Y k) :
    v 6 ≤ Growth.Y k := by
  have r := d.ref
  have n := r.hp.1
  have hk := d.hk
  have hm := d.hm
  have te : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun r.tv 0
  have tr : v 4+v 5+v 6+v 7 = R := congrFun r.tv 1
  by_contra! gt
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
  linarith only [high,te,tr,low,gt,n 2,n 3,n 5,
    mul_le_mul_of_nonneg_right tau (n 2).le,mul_le_mul_of_nonneg_right b (n 7).le,
    mul_le_mul_of_nonneg_right d.load (add_pos (n 0) (n 7)).le,
    mul_le_mul_of_nonneg_left (show v 0+v 7 ≤ E by linarith only [te,n 1,n 2,n 3,n 5]) d.ep.le]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.no_face
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
