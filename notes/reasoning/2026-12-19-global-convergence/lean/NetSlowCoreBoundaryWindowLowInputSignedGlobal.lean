import NetSlowCoreBoundaryWindowLowInputSignedBuild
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

theorem signed_global (w : SignedClock k E R P T) (hm : 0 < m)
    (mild : m ≤ 8*SlowCore.speed k E R) (slow : 1000*T*k 7 ≤ 1) : Cut.ClassGlobal k m E R := by
  have hk := w.pos
  have he := w.he
  have hr := w.hr
  obtain ⟨v,hp⟩ := Growth.equilibrium_exists hk hm he hr
  have tp := Critical.equilibrium_totals hm _ hp.2
  apply Cut.class_global hk he hr hm.le (by intro e; exact (hm.ne' e).elim)
  intro S hs _
  have eqv (u : Species) (hu : u ∈ S) : u = v := by
    have h := core_with hs hp tp
    have hv := mem_insert v S
    obtain ⟨q,hq,mx⟩ := h.compact.exists_isMaxOn ⟨v,hv⟩
      (show Continuous (fun z : Species => |z 5-v 5|) by fun_prop).continuousOn
    obtain ⟨z,hz,lim,e⟩ := row_single h (funext hp.2) hq 5
    have bd (x) (hx : x ∈ insert v S) : |x 5-v 5| ≤ |z 5-v 5| := le_trans (mx hx) lim
    obtain ⟨a,b,r⟩ := signed_build w hm mild h hp tp hv bd (abs_nonneg _) slow
    have zero (x) (hx : x ∈ S) := signed_stop r hz rfl e bd (mem_insert_of_mem v hx)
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
#print axioms Rim.Window.LowInput.signed_global
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
