import NetSlowCoreBoundaryWindowLowInputBridgeBuild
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

theorem bridge_global (w : TransferWindow k E R H P T) (hm : 0 < m)
    (mild : m ≤ 8*SlowCore.speed k E R) : Cut.ClassGlobal k m E R := by
  have hk := w.pos
  have he := w.he
  have hr := w.hr
  obtain ⟨v,hp⟩ := Growth.equilibrium_exists hk hm he hr
  have tp := Critical.equilibrium_totals hm _ hp.2
  apply Cut.class_global hk he hr hm.le (by intro e; exact (hm.ne' e).elim)
  intro S hs _
  have eqv (u : Species) (hu : u ∈ S) : u = v := by
    obtain ⟨a,ha,mx⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩
      (show Continuous (fun z => mag5 (z-v)) by unfold mag5 SlowCore.size; fun_prop).continuousOn
    let M := mag5 (a-v)
    have bd (z) (hz : z ∈ S) : mag5 (z-v) ≤ M := mx hz
    have tight : M ≤ 0 := by
      by_contra! pos
      obtain ⟨d,b,r⟩ := bridge_build w hm mild hs hp tp bd pos
      exact bridge_stop r ha rfl
    have c := nonpos_of_mul_nonpos_right ((c_peak hk hm.le hs hp tp bd hu).trans
      (mul_nonpos_of_nonneg_of_nonpos (speed_pos hk he hr).le tight)) (hk 7)
    have l := (bd u hu).trans tight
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
#print axioms Rim.Window.LowInput.bridge_global
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
