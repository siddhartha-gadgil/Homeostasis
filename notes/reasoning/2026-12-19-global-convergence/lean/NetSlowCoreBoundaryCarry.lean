import NetSlowCoreBoundaryProjectRate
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
theorem push_field {x : Species} (hx : x ∈ S)
    (t : ℝ) : q.push t x (velocity k m E R x) = velocity k m E R (q.move t x) := by
  have d {y : Species} (hy : y ∈ S) :
      HasDerivAt (fun s => q.clock s y) (velocity k m E R y) 0 := by
    have a := (physical q hm h.minimal.1 hy 0).2
    rw [show q.move 0 y = y by simp [Model.move]] at a
    exact a
  exact Flow.fderiv_apply_of_hasDerivAt (ϕ := q.clock) (t := t) (x := x)
    (d hx) (d (physical q hm h.minimal.1 hx t).1) (q.move_diff _ _)

def raw (t : ℝ) (u : Pair) : Pair := (q.move t u.1,q.push t u.1 u.2)

def valid (k : Nine.Rates) (m E R : ℝ) (S : Set Species) (u : Pair) :=
  u.1 ∈ S ∧ transversePair k m E R u

include hm h in
theorem carry {u : Pair} (hu : valid k m E R S u) (t : ℝ) :
    valid k m E R S (raw q t u) := by
  have a := (physical q hm h.minimal.1 hu.1 t).1
  refine ⟨a,push_total q hm h.minimal.1 hu.1 hu.2.1 t,fun c eq => ?_⟩
  have back := congrArg (q.push (-t) (q.move t u.1)) eq
  simp only [raw] at back
  rw [map_smul,push_field q hm h a,← ContinuousLinearMap.comp_apply,
    ← q.push_add,← q.move_add,neg_add_cancel,q.push_zero,
    ContinuousLinearMap.id_apply,show q.move 0 u.1 = u.1 by simp [Model.move]] at back
  exact hu.2.2 c back

def normalize (k : Nine.Rates) (m E R : ℝ) (u : Pair) : Pair :=
  (u.1,Transverse.unit (velocity k m E R u.1) u.2)

include h in
theorem normal_mem {u : Pair} (hu : valid k m E R S u) :
    normalize k m E R u ∈ sectionSet k m E R S :=
  member h.minimal.1 h.nonzero hu.1 hu.2

end Rim
#print axioms Rim.carry
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
