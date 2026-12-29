import NetSlowCoreBoundaryWindowLowInputMidpointWindow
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


theorem excursion_read {t : ℝ} (w : Excursion k m E R P T L S v) (hm : 0 < m)
    (pt : 0 < t) (bd : ∀ z ∈ S, ∀ i : Fin 6, i ≤ 3 → |six (z-v) i| ≤ 5*(t*L))
    (slow : 200*magnify k*t*L ≤ M) (mp : 0 ≤ M) :
    ∃ a b, Readout k m E R M a b S v := by
  have hs := w.core
  have hp := w.hp
  have tp := hs.totals _ w.hv
  have hk := w.pos
  have n := hp.1
  have cap := w.cap
  let a := v 6/Growth.Y k
  have ap : 0 ≤ a := (div_pos (n 6) (Growth.Y_pos hk)).le
  have al : a ≤ 1 := (div_le_one (Growth.Y_pos hk)).mpr cap
  let b := (1-a)*k 7/(k 6+k 7+k 5*v 3)
  have p := add_pos (add_pos (hk 6) (hk 7)) (mul_pos (hk 5) (n 3))
  have bn : 0 ≤ b := div_nonneg (mul_nonneg (sub_nonneg.mpr al) (hk 7).le) p.le
  have bu : b ≤ 1 := (div_le_one p).mpr (by
    linarith only [mul_nonneg ap (hk 7).le,hk 6,mul_pos (hk 5) (n 3)])
  have p0 := mul_nonneg pt.le w.ln
  have h := mul_le_mul_of_nonneg_left (magnify_one hk) p0
  refine ⟨a,b,hk,hm,hs,hp,tp,mp,⟨ap,al⟩,div_mul_cancel₀ _ (Growth.Y_pos hk).ne',
    ⟨bn,bu⟩,div_mul_cancel₀ _ p.ne',.inr ?_,?_⟩
  · intro z hz
    apply (critical_compare hk (hs.totals _ hz) tp (bd z hz)).trans
    unfold magnify at slow
    linarith only [slow,mp]
  intro z hz i hi
  linarith only [slow,h,mp,bd z hz i hi]

theorem midpoint_read (w : Midpoint k m E R P T L S v) (he : 0 < E) (hm : 0 < m)
    (slow : 200*magnify k*(T+1/k 10)*L ≤ M) (mp : 0 ≤ M) :
    ∃ a b, Readout k m E R M a b S v := by
  exact excursion_read w.toExcursion hm (add_pos w.pt (one_div_pos.mpr (w.pos 10)))
    (fun _ hz => midpoint_sensor w he (by intro j; exact (hm.ne' j).elim) hz) slow mp
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.midpoint_read
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
