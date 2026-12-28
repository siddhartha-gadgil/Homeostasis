import NetSlowCoreBoundaryGramFrame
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

def dissipates (J : Robust.Form) := ∀ v, tangent v → Robust.rate P J v < 0

theorem both_negative (pos : coercive P) {J : Robust.Form} (neg : dissipates P J)
    {f v : Species} (hf : tangent f) (hv : tangent v) : planeSlope P J f v < 0 :=
  add_neg (mul_neg_of_neg_of_pos (neg f hf) (pos v hv))
    (mul_neg_of_pos_of_neg (pos f hf) (neg v hv))

theorem nearby (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hp : Growth.PositiveSteady k m E R p) :
    ∃ P : Robust.Form, coercive P ∧
      ∀ᶠ J in 𝓝 (full k m p), dissipates P J := by
  obtain ⟨M,a,pa,low,neg⟩ := near_form hk hm hp
  refine ⟨M,fun v h => lt_of_lt_of_le (mul_pos pa (sq_pos_of_pos (norm_pos_iff.mpr h.2))) (low v h.1),?_⟩
  exact neg.mono fun _ j v h => j v h.1 h.2

end Rim
#print axioms Rim.nearby
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
