import NetSlowCoreBoundaryWindowLowInputSignedGlobal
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

theorem free_transfer_global (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (hm : 0 ≤ m) (hy : m = 0 → Growth.Y k < R)
    (load : 9*input k ≤ k 1) (ex : 1000 ≤ k 10*holdTime k)
    (slow : 1000*transit k*SlowCore.speed k E R ≤ 1)
    : Cut.ClassGlobal k m E R := by
  have d := add_pos (hk 3) (hk 4)
  have ip : 0 < input k := div_pos (mul_pos (hk 2) (hk 4)) d
  have w : SignedClock k E R (holdTime k) (transit k) :=
    ⟨clock_read hk ex,he,hr,by linarith only [ip,load],slow⟩
  have h := slow
  unfold SlowCore.speed at h
  rw [mul_min_of_nonneg _ _ (by have := w.pt; positivity),min_le_iff] at h
  rcases h with j|q
  swap
  · apply room_global hk he hr hm hy load ex slow
    left
    rw [← mul_div_assoc,div_le_iff₀ (add_pos (hk 6) (hk 7))] at q
    linarith only [q,mul_pos (mul_pos w.pt (hk 7)) (mul_pos (hk 5) he),
      mul_pos (mul_pos w.pt (hk 7)) (mul_pos (hk 5) hr)]
  rcases hm.eq_or_lt with e|p
  · subst m
    exact rest_global hk he hr (hy rfl) (by linarith [w.ratio_le]) ex slow
  rcases le_total m (8*SlowCore.speed k E R) with mild|high
  · exact signed_global w p mild j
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

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.free_transfer_global
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
