import NetSlowCoreBoundaryWindowLowInputRangeLarge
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

open AllCapture
variable {ε U c T P : ℝ}

theorem Residence.exchange (w : Residence k P T) :
    Sensor.ratio k * k 1 = input k ∧ Sensor.ratio k * P = delayA k := by
  have d := add_pos (w.pos 3) (w.pos 4)
  have f := w.pos 1
  have a : Sensor.ratio k * k 1 = input k := by
    unfold Sensor.ratio input
    field_simp
  refine ⟨a,?_⟩
  have ip : 0 < input k := div_pos (mul_pos (w.pos 2) (w.pos 4)) d
  apply mul_left_cancel₀ (w.pos 0).ne'
  unfold delayA
  rw [mul_left_comm,w.adp,← mul_assoc,a,mul_one_div_cancel ip.ne',mul_one_div_cancel (w.pos 0).ne']


set_option maxHeartbeats 2000000 in
theorem range_supply (w : Residence k P T) (hp : Growth.PositiveSteady k m E R v)
    (he : 0 < E) (hm : 0 ≤ m) (bf : 1/k 10 ≤ P)
    (time : 100*magnify k*T*m ≤ 1) :
    4*(P*(k 7*v 5+m*E)) ≤ 5*v 0 ∧ v 7 ≤ P*(k 7*v 5+m*E) := by
  have small : 100*m*T ≤ 1 := by
    linarith only [time,mul_le_mul_of_nonneg_right (magnify_one w.pos) (mul_nonneg w.pt.le hm)]
  have exchange : 100*m ≤ k 0 := by
    have g : delayA k ≤ magnify k*T := by
      rw [← w.exchange.2]
      apply mul_le_mul _ w.le w.pp.le (one_pos.trans_le (magnify_one w.pos)).le
      unfold magnify Cut.factor
      linarith only [(Critical.coeff w.pos).2.2.1]
    have q : 1/k 0*(100*m) ≤ 1 := by
      change delayA k*(100*m) ≤ 1
      linarith only [time,mul_le_mul_of_nonneg_right g hm]
    rwa [one_div,inv_mul_eq_div,div_le_one (w.pos 0)] at q
  let j := k 7*v 5+m*E
  have a := hp.2 0
  have h := hp.2 7
  have y := hp.2 6
  have z := hp.2 2
  have r := hp.2 1
  simp [envz_field] at a h y z r
  have n := hp.1
  have q (i) := mul_nonneg hm (n i).le
  have f : j = k 4*v 2+m*mobile v := by
    unfold j mobile
    linarith only [a,h,z,r]
  have o : k 10*v 7 ≤ j := by
    unfold j
    linarith only [h,y,q 6,q 7,mul_nonneg hm he.le]
  have pj := (mul_pos (w.pos 10) (n 7)).trans_le o
  have l : k 4*v 2+m*v 2 ≤ j := by
    unfold mobile at f
    linarith only [f,q 0,q 1,q 7]
  have e : v 2 ≤ (1/k 4)*j := by
    apply le_of_mul_le_mul_left _ (w.pos 4)
    linarith only [l,q 2,congrArg (fun x => x*j) (mul_one_div_cancel (w.pos 4).ne')]
  have g : v 1 ≤ (1/input k)*j := by
    apply le_of_mul_le_mul_left _ (w.pos 2)
    linarith only [z,l,congrArg (fun x => x*j) w.atp,mul_le_mul_of_nonneg_left e (w.pos 3).le]
  have b : v 0 ≤ P*j := by
    apply le_of_mul_le_mul_left _ (w.pos 0)
    linarith only [a,h,q 0,q 7,congrArg (fun x => x*j) w.adp,mul_le_mul_of_nonneg_left g (w.pos 1).le]
  have d : v 7 ≤ P*j := by
    linarith only [mul_le_mul_of_nonneg_left o (one_div_pos.mpr (w.pos 10)).le,
      mul_le_mul_of_nonneg_right bf pj.le,congrArg (fun y => y*v 7) (one_div_mul_cancel (w.pos 10).ne')]
  have lim : mobile v ≤ 2*T*j := by
    unfold mobile
    linarith only [b,g,e,d,mul_pos w.pt pj,congrArg (fun x => x*j) w.total,mul_le_mul_of_nonneg_right w.le pj.le]
  have high : 9*j ≤ 10*k 4*v 2 := by
    linarith only [f,mul_le_mul_of_nonneg_left lim hm,mul_le_mul_of_nonneg_right small pj.le,pj]
  have low : (1/input k)*(k 4*v 2) ≤ v 1 := by
    apply le_of_mul_le_mul_left _ (w.pos 2)
    have t : (1/k 4)*(k 4*v 2) = v 2 := by
      rw [← mul_assoc,one_div_mul_cancel (w.pos 4).ne',one_mul]
    linarith only [z,q 2,congrArg (fun x => x*(k 4*v 2)) w.atp,congrArg (fun x => k 3*x) t]
  have cost : 4*(P*j) ≤ 5*v 0 := by
    apply le_of_mul_le_mul_left _ (w.pos 0)
    linarith only [a,h,mul_le_mul_of_nonneg_left low (w.pos 1).le,
      congrArg (fun x => x*(k 4*v 2)) w.adp,mul_le_mul_of_nonneg_left high (mul_pos (w.pos 0) w.pp).le,
      mul_le_mul_of_nonneg_right exchange (n 0).le,mul_le_mul_of_nonneg_right exchange (n 7).le,
      mul_le_mul_of_nonneg_left d (w.pos 0).le,mul_pos (w.pos 0) (n 0)]
  exact ⟨cost,d⟩
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.range_supply
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
