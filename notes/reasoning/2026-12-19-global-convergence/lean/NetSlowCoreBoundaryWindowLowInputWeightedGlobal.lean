import NetSlowCoreBoundaryWindowLowInputWeightedHigh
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


theorem weighted_transfer_global (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (hm : 0 ≤ m) (hy : m = 0 → Growth.Y k < R)
    (ex : 1000 ≤ k 10*holdTime k)
    (slow : 1000*transit k*SlowCore.speed k E R*max 1 (Sensor.ratio k) ≤ 1) :
    Cut.ClassGlobal k m E R := by
  have w : WeightedClock k E R (holdTime k) (transit k) (max 1 (Sensor.ratio k)) :=
    ⟨clock_read hk ex,he,hr,le_max_left _ _,le_max_right _ _,slow⟩
  rcases hm.eq_or_lt with e|hm
  · subst m
    exact weighted_closed w (hy rfl)
  rcases le_total m (8*SlowCore.speed k E R) with mild|high
  swap
  · exact weighted_high w hm high
  obtain ⟨v,hp⟩ := Growth.equilibrium_exists hk hm he hr
  have tp := Critical.equilibrium_totals hm _ hp.2
  apply Cut.class_global hk he hr hm.le (by intro e; exact (hm.ne' e).elim)
  intro S hs _
  have eqv (u : Species) (hu : u ∈ S) : u = v := by
    have h := core_with hs hp tp
    have hv := mem_insert v S
    have zero (x) (hx : x ∈ S) := weighted_core w hm mild h hp hv (mem_insert_of_mem v hx)
    have c := nonpos_of_mul_nonpos_right (show k 7*|(u-v) 5| ≤ 0 by
      simpa using c_peak hk hm.le hs hp tp zero hu) (hk 7)
    have l := zero u hu
    obtain ⟨h3,h4⟩ := pools (hs.totals u hu) tp
    unfold mag5 SlowCore.size at l
    have az := vanish (v := fun i => |(u-v) i|) (fun _ => abs_nonneg _) h3 h4
      (by unfold AllCapture.total; linarith only [l,c])
    ext i
    exact sub_eq_zero.mp (abs_eq_zero.mp (congrFun az i))
  exact fun a ha b hb => (eqv a ha).trans (eqv b hb).symm

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.weighted_transfer_global
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
