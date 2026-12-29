import NetSlowCoreBoundaryWindowLowInputRangeSmall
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


theorem range_sensor (w : Excursion k m E R P T L S v) (he : 0 < E)
    (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z) (ph : 1 ≤ H)
    (margin : H*(1/k 10)+P ≤ H*P) (time : 100*magnify k*T*m ≤ 1)
    (hu : u ∈ S) (i : Fin 6) (hi : i ≤ 3) :
    |six (u-v) i| ≤ 5*((5*H*(T+1/k 10))*L) := by
  have hk := w.pos
  have h := one_pos.trans_le ph
  have o := one_div_pos.mpr (hk 10)
  have bf : 1/k 10 ≤ P := by
    apply le_of_mul_le_mul_left _ h
    linarith only [margin,w.pp]
  rcases le_total (v 0) (8*H*(P*L)) with low|big
  · linarith only [range_small w he hw ph bf time low hu i hi]
  let d := k 8/(k 9+k 10+m)
  have b := add_pos (hk 9) (hk 10)
  have p := add_pos_of_pos_of_nonneg b w.hm
  have dp : 0 < d := div_pos (hk 8) p
  have dk : d*(k 9+k 10+m) = k 8 := div_mul_cancel₀ _ p.ne'
  have q : d*v 6*P ≤ 1/k 10 := by
    apply le_of_mul_le_mul_left _ p
    linarith only [w.toResidence.target,mul_le_mul_of_nonneg_left w.cap (mul_pos (hk 8) w.pp).le,
      congrArg (fun y => v 6*P*y) dk,mul_nonneg w.hm o.le]
  have g : H*(d*v 6)+1 ≤ H := by
    apply le_of_mul_le_mul_right _ w.pp
    linarith only [margin,mul_le_mul_of_nonneg_left q h.le]
  linarith only [range_large w ph bf dk dp g big hu i hi,
    mul_nonneg (mul_pos h w.pt).le w.ln,mul_nonneg (mul_pos h o).le w.ln]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.range_sensor
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
