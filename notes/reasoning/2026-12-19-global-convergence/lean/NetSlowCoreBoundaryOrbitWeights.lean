import NetSlowCoreBoundaryOrbitLinear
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

def gauge (C : ℝ) (i : Fin 9) : Pair → ℝ := sizeQ C i ∘ minors

theorem nonneg {C : ℝ} (hc : C ∈ Icc 1 4) (i : Fin 9) (x : Minor) : 0 ≤ sizeQ C i x :=
  (mul_nonneg (by norm_num : (0:ℝ) ≤ 9)
    (show 0 ≤ Hex.mass (transform i x) by unfold Hex.mass; positivity)).trans (lower_bound hc i x)

theorem scaleQ (C : ℝ) (i : Fin 9) (x : Minor) (t : ℝ) :
    sizeQ C i (t • x) = t^2 * sizeQ C i x := by
  have z : transform i 0 = 0 := by
    have e := transform_line i 0 0 1
    simpa using e
  have d (y) : family C i 0 y = 0 := by simp [family,value,z,mat_zero]
  have e := family_line C i 0 x t
  rw [zero_add,d,show sizeQ C i 0 = 0 from d _,mul_zero,add_zero,zero_add] at e
  exact e

theorem smoothQ (C : ℝ) (i : Fin 9) : ContDiff ℝ 1 (sizeQ C i) := by
  have s (n) : ContDiff ℝ 1 (fun x => value n i x x) := (mat_smooth n).comp (transform_smooth i)
  exact ((contDiff_const.mul (s 0)).add (contDiff_const.mul (s 1))).add (contDiff_const.mul (s 2))

set_option maxHeartbeats 2400000 in
theorem good {C : ℝ} (hc : C ∈ Icc 1 4) (i : Fin 9) : Weight (gauge C i) := by
  refine ⟨(smoothQ C i).comp minors_smooth,fun u => nonneg hc i (minors u),?_,?_,?_⟩
  · intro f v c
    have eq : minors (f,v-c • f) = minors (f,v) := by
      change Hex.wedge (Hex.coord f) (Hex.coord (v-c • f)) = _
      rw [sub_eq_add_neg,← neg_smul,coord_line]
      ext j
      fin_cases j <;> simp [minors,Hex.wedge,smul_eq_mul] <;> ring
    exact congrArg (sizeQ C i) eq
  · intro f v c
    have eq : minors (f,c • v) = c • minors (f,v) := by
      ext j
      fin_cases j <;> simp [minors,coord_scale,Hex.wedge,smul_eq_mul] <;> ring
    exact (congrArg (sizeQ C i) eq).trans (scaleQ _ _ _ _)
  intro u c
  have eq : minors (c • u) = c^2 • minors u := by
    ext j
    fin_cases j <;> simp [minors,coord_scale,Hex.wedge,smul_eq_mul] <;> ring
  change sizeQ C i (minors _) = c^4*sizeQ C i (minors u)
  rw [eq,scaleQ]
  ring


end OrbitMetric
end Rim
#print axioms Rim.OrbitMetric.good
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
