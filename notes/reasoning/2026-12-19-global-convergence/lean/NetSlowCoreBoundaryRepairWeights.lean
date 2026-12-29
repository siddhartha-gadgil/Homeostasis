import NetSlowCoreBoundaryRepairTransport
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
open Envelope
open Hex
namespace OrbitMetric
namespace Repair
variable {C b K : ℝ}


variable (P : Op)
def gauge (C : ℝ) (P : Op) (i : Fin 9) (u : Pair) :=
  sizeQ C 0 (P (tr i (minors u)))

set_option maxHeartbeats 2400000 in
theorem good {C : ℝ} (hc : C ∈ Icc 1 4) (i : Fin 9) : Weight (gauge C P i) := by
  refine ⟨(smoothQ C 0).comp (P.contDiff.comp ((tr i).contDiff.comp minors_smooth)),fun u => nonneg hc 0 (P (tr i (minors u))),?_,?_,?_⟩
  · intro f v c
    have eq : minors (f,v-c • f) = minors (f,v) := by
      change Hex.wedge (Hex.coord f) (Hex.coord (v-c • f)) = _
      rw [sub_eq_add_neg,← neg_smul,coord_line]
      ext j
      fin_cases j <;> simp [minors,Hex.wedge,smul_eq_mul] <;> ring
    unfold gauge; rw [eq]
  · intro f v c
    have eq : minors (f,c • v) = c • minors (f,v) := by
      ext j
      fin_cases j <;> simp [minors,coord_scale,Hex.wedge,smul_eq_mul] <;> ring
    unfold gauge; rw [eq,map_smul,map_smul,scaleQ]
  intro u c
  have eq : minors (c • u) = c^2 • minors u := by
    ext j
    fin_cases j <;> simp [minors,coord_scale,Hex.wedge,smul_eq_mul] <;> ring
  unfold gauge
  rw [eq,map_smul,map_smul,scaleQ]
  ring



end Repair
end OrbitMetric
end Rim
#print axioms Rim.OrbitMetric.Repair.good
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
