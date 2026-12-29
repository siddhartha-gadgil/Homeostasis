import NetSlowCoreBoundaryWindowLowInputMidpointCore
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


theorem excursion_local {t : ℝ} (w : ExcursionTest k m E R P T t) (hy : m = 0 → Growth.Y k < R) :
    Cut.ClassGlobal k m E R := by
  have hk := w.pos
  have hm := w.hm
  have he := w.he
  have hr := w.hr
  obtain ⟨v,hp,tp⟩ := steady hk hm he hr hy
  apply Cut.class_global hk he hr hm hy
  intro S hs hw
  have eqv (u : Species) (hu : u ∈ S) : u = v := by
    have h := core_with hs hp tp
    have hv := mem_insert v S
    have hb : m = 0 → ∀ z ∈ insert v S, 0 < Critical.W k z := by
      intro e z hz
      rcases hz with rfl|hz
      · obtain ⟨ra,ta,be,_⟩ := Critical.coeff hk
        have n := hp.1
        unfold Critical.W
        have := n 0
        have := n 1
        have := n 2
        have := n 4
        have := n 5
        have := n 7
        positivity
      exact hw e z hz
    have zero (x) (hx : x ∈ S) := excursion_core w h hp hv hb (mem_insert_of_mem v hx)
    have c := nonpos_of_mul_nonpos_right (show k 7*|(u-v) 5| ≤ 0 by
      simpa using c_peak hk hm hs hp tp zero hu) (hk 7)
    have l := zero u hu
    obtain ⟨h3,h4⟩ := pools (hs.totals u hu) tp
    unfold mag5 SlowCore.size at l
    have az := vanish (v := fun i => |(u-v) i|) (fun _ => abs_nonneg _) h3 h4
      (by unfold AllCapture.total; linarith only [l,c])
    ext i
    exact sub_eq_zero.mp (abs_eq_zero.mp (congrFun az i))
  exact fun a ha b hb => (eqv a ha).trans (eqv b hb).symm


theorem midpoint_local (w : MidWindow k m E R P T) (hy : m = 0 → Growth.Y k < R) :
    Cut.ClassGlobal k m E R := by
  exact excursion_local w.test hy
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.midpoint_local
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
