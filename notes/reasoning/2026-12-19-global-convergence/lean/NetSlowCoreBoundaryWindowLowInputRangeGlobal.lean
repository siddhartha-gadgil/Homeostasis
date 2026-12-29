import NetSlowCoreBoundaryWindowLowInputRangeSensor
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

set_option maxHeartbeats 1800000 in
theorem range_all (w : Residence k P T) (he : 0 < E) (hr : 0 < R)
    (hm : 0 ≤ m) (hy : m = 0 → Growth.Y k < R) (ph : 1 ≤ H)
    (margin : H*(1/k 10)+P ≤ H*P)
    (slow : 1000*magnify k*(T+1/k 10)*H*SlowCore.speed k E R ≤ 1) :
    Cut.ClassGlobal k m E R := by
  have hk := w.pos
  have hp := one_pos.trans_le ph
  have hn := speed_pos hk he hr
  have gp := one_pos.trans_le (magnify_one hk)
  have ot := one_div_pos.mpr (hk 10)
  have tp := add_pos w.pt ot
  have pos := mul_pos (mul_pos gp tp) hn
  have l : 1000*magnify k*(T+1/k 10)*SlowCore.speed k E R ≤ 1 := by
    linarith only [slow,mul_le_mul_of_nonneg_left ph pos.le]
  have t : 100*magnify k*T*(8*H*SlowCore.speed k E R) ≤ 1 := by
    linarith only [slow,mul_pos (mul_pos gp ot) (mul_pos hp hn),mul_pos (mul_pos gp w.pt) (mul_pos hp hn)]
  rcases le_total m (8*H*SlowCore.speed k E R) with mild|high
  · apply excursion_local (P:=P) (T:=T) (t:=5*H*(T+1/k 10)) _ hy
    refine ⟨w,he,hr,hm,mul_pos (mul_pos (by norm_num) hp) tp,?_,?_,?_⟩
    · linarith only [slow]
    · linarith only [slow,l,pos,mul_le_mul_of_nonneg_left mild (mul_pos gp tp).le]
    intro L S v f hw _ _ z hz
    apply range_sensor f he hw ph margin _ hz
    linarith only [t,mul_le_mul_of_nonneg_left mild (mul_pos gp w.pt).le]
  have p := (mul_pos (mul_pos (by norm_num : (0:ℝ) < 8) hp) hn).trans_le high
  have time : 100*T*(8*H)*SlowCore.speed k E R ≤ 1 := by
    linarith only [t,mul_le_mul_of_nonneg_right (magnify_one hk)
      (mul_pos w.pt (mul_pos hp hn)).le]
  have delay : 16 ≤ 8*H*P*k 10 := by
    have q : 2*(1/k 10) ≤ H*P := by
      have j : 1/k 10 ≤ P := by
        apply le_of_mul_le_mul_left _ hp
        linarith only [margin,w.pp]
      linarith only [j,margin,mul_le_mul_of_nonneg_right ph ot.le]
    linarith only [mul_le_mul_of_nonneg_right q (hk 10).le,one_div_mul_cancel (hk 10).ne']
  exact directed_global hk he hr p (by linarith only [high,mul_le_mul_of_nonneg_right ph hn.le])
    (.inl (midpoint_high w p hn l time delay high))

theorem range_global (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (hm : 0 ≤ m) (hy : m = 0 → Growth.Y k < R)
    (test : 1/k 10 + 1000*magnify k*(transit k+1/k 10)*holdTime k*SlowCore.speed k E R ≤
      holdTime k) : Cut.ClassGlobal k m E R := by
  have w := residence_read hk
  have p := one_pos.trans_le (magnify_one hk)
  have o := one_div_pos.mpr (hk 10)
  have r := mul_pos (mul_pos (mul_pos p (add_pos w.pt o)) w.pp) (speed_pos hk he hr)
  have d : 0 < holdTime k-1/k 10 := by linarith only [test,r]
  let H := holdTime k/(holdTime k-1/k 10)
  have ph : 1 ≤ H := (one_le_div d).mpr (by linarith only [o])
  have id : H*(holdTime k-1/k 10) = holdTime k := div_mul_cancel₀ _ d.ne'
  apply range_all w he hr hm hy ph (by linarith only [id])
  apply le_of_mul_le_mul_right _ d
  linarith only [test,congrArg (fun x => 1000*magnify k*(transit k+1/k 10)*SlowCore.speed k E R*x) id]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.range_global
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
