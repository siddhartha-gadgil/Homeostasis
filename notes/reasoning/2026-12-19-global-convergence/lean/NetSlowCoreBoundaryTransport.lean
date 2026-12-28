import NetSlowCoreBoundaryNormalize
import NetSlowCoreBoundaryRescale
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
variable (q : Model k E R (region m E R))
variable (hm : 0 ≤ m) (h : Edge k m E R p S)

include hm h in
theorem normalize_push {u : Pair} (hu : valid k m E R S u) (t : ℝ) :
    normalize k m E R (raw q t (normalize k m E R u)) =
    normalize k m E R (raw q t u) := by
  simp only [normalize,raw,Prod.mk.injEq,true_and]
  conv_lhs => arg 2; rw [Transverse.unit,strip,map_smul,map_sub,map_smul,push_field q hm h hu.1]
  have a := h.nonzero (q.move t u.1) (physical q hm h.minimal.1 hu.1 t).1
  exact rescale a (q.push t u.1 u.2)
    (inv_pos.mpr (norm_pos_iff.mpr (nz hu.2))) (Transverse.coeff (velocity k m E R u.1) u.2)

theorem shift_path {u : Pair} (hu : valid k m E R S u) (s t : ℝ) :
    shift q hm h t (path q hm h hu s) = path q hm h hu (s+t) := by
  apply Subtype.ext
  change normalize k m E R (raw q t (normalize k m E R (raw q s u))) =
    normalize k m E R (raw q (s+t) u)
  rw [normalize_push q hm h (carry q hm h hu s),add_comm s t]
  simp only [raw,q.move_add,q.push_add,ContinuousLinearMap.comp_apply]

end Rim
#print axioms Rim.shift_path
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
