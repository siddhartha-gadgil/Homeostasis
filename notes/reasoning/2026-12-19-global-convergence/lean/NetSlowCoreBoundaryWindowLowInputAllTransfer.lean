import NetSlowCoreBoundaryWindowLowInputBridgeGlobal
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

theorem transfer_either (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (hm : 0 ≤ m) (hy : m = 0 → Growth.Y k < R)
    (unit : 1 ≤ H) (load : 9*input k ≤ k 1)
    (ex : 1000 ≤ k 10*holdTime k)
    (fast : 1000*H ≤ k 10*transit k)
    (slow : 1000*transit k*SlowCore.speed k E R*H ≤ 1)
    (pool : 2*R*(k 6+k 7+k 5*R) ≤ H*E*(k 6+k 7) ∨ roomTest k E R (transit k)) :
    Cut.ClassGlobal k m E R := by
  have d := add_pos (hk 3) (hk 4)
  have ip : 0 < input k := div_pos (mul_pos (hk 2) (hk 4)) d
  have w : TransferWindow k E R H (holdTime k) (transit k) :=
    ⟨clock_read hk ex,he,hr,unit,by linarith only [ip,load],fast,slow,pool⟩
  rcases hm.eq_or_lt with e|p
  · subst m
    apply rest_global hk he hr (hy rfl) (by linarith [w.ratio_le]) ex
    linarith only [slow,mul_le_mul_of_nonneg_left unit (mul_pos w.pt (speed_pos hk he hr)).le]
  rcases le_total m (8*SlowCore.speed k E R) with mild|high
  · exact bridge_global w p mild
  apply directed_global hk he hr p high
  right
  have q : feed k m ≤ input k := div_le_div_of_nonneg_left (mul_pos (hk 2) (hk 4)).le d
    (by linarith only [p])
  have id : k 0*holdTime k*input k = k 1 := by
    rw [w.adp,mul_assoc,one_div_mul_cancel ip.ne',mul_one]
  have a : 1000*(k 0*input k) ≤ k 1*k 10 := by
    linarith only [mul_le_mul_of_nonneg_right ex (mul_pos (hk 0) ip).le,
      congrArg (fun x => x*k 10) id]
  linarith only [a,mul_le_mul_of_nonneg_right load hm,mul_pos (hk 0) ip,
    mul_le_mul_of_nonneg_right q (hk 0).le,mul_le_mul_of_nonneg_right q hm]

theorem transfer_all_growth (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (hm : 0 ≤ m) (hy : m = 0 → Growth.Y k < R)
    (unit : 1 ≤ H) (load : 9*input k ≤ k 1)
    (ex : 1000 ≤ k 10*holdTime k)
    (fast : 1000*H ≤ k 10*transit k)
    (slow : 1000*transit k*SlowCore.speed k E R*H ≤ 1)
    (pool : 2*R*(k 6+k 7+k 5*R) ≤ H*E*(k 6+k 7)) :
    Cut.ClassGlobal k m E R := by
  exact transfer_either hk he hr hm hy unit load ex fast slow (.inl pool)

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.transfer_either
#print axioms Rim.Window.LowInput.transfer_all_growth
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
