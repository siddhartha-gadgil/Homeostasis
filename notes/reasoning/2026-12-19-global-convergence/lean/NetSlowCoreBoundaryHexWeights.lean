import NetSlowCoreBoundaryHexSmooth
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
namespace Hex

def weight (i : Fin 3) : Pair → ℝ := q i ∘ minors

theorem coord_line (x y : Species) (t : ℝ) :
    coord (x+t • y) = coord x + t • coord y := by
  ext j
  fin_cases j <;> simp [coord,smul_eq_mul]; ring

theorem coord_scale (x : Species) (t : ℝ) : coord (t • x) = t • coord x := by
  ext j
  fin_cases j <;> simp [coord,smul_eq_mul]; ring

theorem q_scale (i : Fin 3) (x : Minor) (t : ℝ) : q i (t • x) = t^2*q i x := by
  have e := q_line i 0 x t
  have z (y : Minor) : bil i 0 y = 0 := by
    have c : col i 0 = 0 := by
      ext j; fin_cases i <;> fin_cases j <;> simp [col,donorCol,diffCol]
    simp [bil,c,back,front]
  rw [zero_add,z,show q i 0 = 0 from z _,mul_zero,add_zero,zero_add] at e
  exact e

set_option maxHeartbeats 2400000 in
theorem weights (i : Fin 3) : Weight (weight i) := by
  refine ⟨(q_smooth i).comp minors_smooth,fun u => q_nonneg i (minors u),?_,?_,?_⟩
  · intro f v c
    have eq : minors (f,v-c • f) = minors (f,v) := by
      change wedge (coord f) (coord (v-c • f)) = _
      rw [sub_eq_add_neg,← neg_smul,coord_line]
      ext j
      fin_cases j <;> simp [minors,wedge,smul_eq_mul] <;> ring
    exact congrArg (q i) eq
  · intro f v c
    have eq : minors (f,c • v) = c • minors (f,v) := by
      ext j
      fin_cases j <;> simp [minors,coord_scale,wedge,smul_eq_mul] <;> ring
    exact (congrArg (q i) eq).trans (q_scale _ _ _)
  intro u c
  have eq : minors (c • u) = c^2 • minors u := by
    ext j
    fin_cases j <;> simp [minors,coord_scale,wedge,smul_eq_mul] <;> ring
  change q i (minors _) = c^4*q i (minors u)
  rw [eq,q_scale]
  ring

end Hex
end Rim
#print axioms Rim.Hex.weights
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
