import NetSlowCoreBoundaryWindowLowInputRestOutput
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

set_option maxHeartbeats 1600000 in
theorem rest_gain (w : Clock k P T) (hp : Growth.PositiveSteady k m E R v)
    (he : 0 < E) (hm : 0 ≤ m) (small : 100*m*T ≤ 1) (exchange : 10*m ≤ k 0) :
    mobile v ≤ 2*T*(k 7*v 5+m*E) ∧ P*(k 7*v 5+m*E) ≤ 2*v 0 ∧
    100*v 7 ≤ v 0 ∧ 100*(k 8*v 6) ≤ k 9+k 10 := by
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
  have d : 1000*v 7 ≤ P*j := by
    linarith only [mul_le_mul_of_nonneg_left o w.pp.le,mul_le_mul_of_nonneg_right w.exit (n 7).le]
  have lim : mobile v ≤ 2*T*j := by
    unfold mobile
    linarith only [b,g,e,d,mul_pos w.pt pj,congrArg (fun x => x*j) w.total,mul_le_mul_of_nonneg_right w.bounds.1 pj.le]
  have high : 9*j ≤ 10*k 4*v 2 := by
    linarith only [f,mul_le_mul_of_nonneg_left lim hm,mul_le_mul_of_nonneg_right small pj.le,pj]
  have low : (1/input k)*(k 4*v 2) ≤ v 1 := by
    apply le_of_mul_le_mul_left _ (w.pos 2)
    have t : (1/k 4)*(k 4*v 2) = v 2 := by
      rw [← mul_assoc,one_div_mul_cancel (w.pos 4).ne',one_mul]
    linarith only [z,q 2,congrArg (fun x => x*(k 4*v 2)) w.atp,congrArg (fun x => k 3*x) t]
  have cost : P*j ≤ 2*v 0 := by
    apply le_of_mul_le_mul_left _ (w.pos 0)
    linarith only [a,h,mul_le_mul_of_nonneg_left low (w.pos 1).le,
      congrArg (fun x => x*(k 4*v 2)) w.adp,mul_le_mul_of_nonneg_left high (mul_pos (w.pos 0) w.pp).le,
      mul_le_mul_of_nonneg_right exchange (n 0).le,mul_le_mul_of_nonneg_right exchange (n 7).le,
      mul_le_mul_of_nonneg_left d (w.pos 0).le,mul_pos (w.pos 0) (n 0)]
  have occ : 500*v 7 ≤ v 0 := by linarith only [d,cost]
  have ma : m ≤ k 10 := by
    apply le_of_mul_le_mul_right _ w.pp
    linarith only [small,w.exit,mul_le_mul_of_nonneg_left w.bounds.1 hm]
  refine ⟨lim,cost,by linarith only [occ,n 7],?_⟩
  apply le_of_mul_le_mul_right _ (n 0)
  linarith only [h,mul_le_mul_of_nonneg_left occ (add_pos (w.pos 9) (w.pos 10)).le,
    mul_le_mul_of_nonneg_right ma (n 7).le,mul_pos (w.pos 9) (n 7),mul_pos (w.pos 10) (n 7)]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.rest_gain
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
