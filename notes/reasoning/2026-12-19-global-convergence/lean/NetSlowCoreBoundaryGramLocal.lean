import NetSlowCoreBoundaryGramNear
import NetSlowCoreBoundaryGramSafe
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
open LeanTheory.CRN Matrix Growth.Jacobian
variable (P : Robust.Form)

theorem local_planes (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hp : Growth.PositiveSteady k m E R p) :
    ∃ P : Robust.Form, coercive P ∧
      ∀ᶠ J in 𝓝 (full k m p), ∀ f, tangent f → Planes P J f := by
  obtain ⟨M,pos,h⟩ := nearby hk hm hp
  exact ⟨M,pos,h.mono fun J neg f hf => ⟨fun v hv _ => both_negative M pos neg hf hv⟩⟩

theorem matrix_cont : Continuous (fun y : Robust.Params × Species => full y.1.1 y.1.2.1 y.2) := by
  have c : Continuous (fun y : Robust.Params × Species => Robust.linear y.1 y.2 y.2) :=
    Robust.linear_cont.comp (f := fun y : Robust.Params × Species => (y.1,y.2,y.2)) (by fun_prop)
  have eq (y : Robust.Params × Species) : Robust.linear y.1 y.2 y.2 = full y.1.1 y.1.2.1 y.2 := by
    rw [Robust.linear,← two_smul ℝ y.2,smul_smul,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul]
  simp_rw [eq] at c
  exact c

theorem near_states (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hp : Growth.PositiveSteady k m E R p) :
    ∃ P : Robust.Form, coercive P ∧
      ∀ᶠ y in 𝓝 (((k,m,E,R) : Robust.Params),p),
        ∀ f, tangent f → Planes P (full y.1.1 y.1.2.1 y.2) f := by
  obtain ⟨M,pos,h⟩ := local_planes hk hm hp
  exact ⟨M,pos,(matrix_cont.continuousAt (x := (((k,m,E,R) : Robust.Params),p))).eventually h⟩

end Rim
#print axioms Rim.near_states
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
