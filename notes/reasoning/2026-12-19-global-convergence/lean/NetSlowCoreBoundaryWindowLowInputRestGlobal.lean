import NetSlowCoreBoundaryWindowLowInputRestBound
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
theorem rest_global (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hy : Growth.Y k < R)
    (load : Sensor.ratio k ≤ 10) (ex : 1000 ≤ k 10*holdTime k)
    (slow : 1000*transit k*SlowCore.speed k E R ≤ 1) :
    Cut.ClassGlobal k 0 E R := by
  have w := clock_read hk ex
  have fac : Cut.factor k ≤ 12 := by
    have b : β k ≤ 1 := (div_le_one (add_pos (hk 9) (hk 10))).mpr (by linarith [hk 9])
    unfold Cut.factor
    linarith only [load,b]
  obtain ⟨v,hp,tp⟩ := steady hk le_rfl he hr (fun _ => hy)
  apply Cut.class_global hk he hr le_rfl (fun _ => hy)
  intro S hs hw
  have eqv (u : Species) (hu : u ∈ S) : u = v := by
    obtain ⟨a,ha,mx⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩
      (show Continuous (fun z => mag5 (z-v)) by unfold mag5 SlowCore.size; fun_prop).continuousOn
    let M := mag5 (a-v)
    have bd (z) (hz : z ∈ S) : mag5 (z-v) ≤ M := mx hz
    have tight : M ≤ 0 := by
      by_contra! pos
      have r := rest_core w hs hp tp bd pos.le slow he hr
      have c : M ≤ (9+2*Cut.factor k)*(M/40) :=
        closed_reconstruct hk he hs (hw rfl) hp tp
          (fun z hz => rest_bound r (mem_insert_of_mem _ hz)) ha
      linarith only [c,mul_le_mul_of_nonneg_right fac pos.le,pos]
    have c := nonpos_of_mul_nonpos_right ((c_peak hk le_rfl hs hp tp bd hu).trans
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
#print axioms Rim.Window.LowInput.rest_global
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
