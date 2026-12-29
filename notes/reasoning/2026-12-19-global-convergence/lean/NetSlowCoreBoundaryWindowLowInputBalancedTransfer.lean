import NetSlowCoreBoundaryWindowLowInputSupplyHigh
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

theorem balanced_transfer_global (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (hm : 0 ≤ m) (hy : m = 0 → Growth.Y k < R)
    (load : input k ≤ k 1) (ex : 1000 ≤ k 10*holdTime k)
    (slow : 1000*transit k*SlowCore.speed k E R ≤ 1)
    : Cut.ClassGlobal k m E R := by
  have w : SignedClock k E R (holdTime k) (transit k) :=
    ⟨clock_read hk ex,he,hr,load,slow⟩
  rcases hm.eq_or_lt with e|p
  · subst m
    exact rest_global hk he hr (hy rfl) (by linarith [w.ratio_le]) ex slow
  rcases le_total m (8*SlowCore.speed k E R) with mild|high
  swap
  · exact directed_global hk he hr p high (.inl (supply_high w.toClock p
      (speed_pos hk he hr) slow high (by linarith only [load,hk 1])))
  have h := slow
  unfold SlowCore.speed at h
  rw [mul_min_of_nonneg _ _ (by have := w.pt; positivity),min_le_iff] at h
  rcases h with j|q
  · exact signed_global w p mild j
  have test : roomTest k E R (transit k) := by
    unfold roomTest
    rw [← mul_div_assoc,div_le_iff₀ (add_pos (hk 6) (hk 7))] at q
    linarith only [q,mul_pos (mul_pos w.pt (hk 7)) (mul_pos (hk 5) he),
      mul_pos (mul_pos w.pt (hk 7)) (mul_pos (hk 5) hr),
      mul_nonneg (hk 5).le (le_max_left (0:ℝ) (R-Growth.Y k-4*E))]
  have g : TransferWindow k E R 1 (holdTime k) (transit k) :=
    ⟨w.toClock,he,hr,le_rfl,load,
      by linarith only [ex,mul_le_mul_of_nonneg_left w.bounds.1 (hk 10).le],
      by simpa using slow,.inr test⟩
  exact bridge_global g p mild
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.balanced_transfer_global
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
