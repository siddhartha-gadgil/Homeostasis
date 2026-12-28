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

structure Planes (J : Robust.Form) (f : Species) : Prop where
  test : ∀ v, tangent v → polar P f v = 0 → planeSlope P J f v < 0

abbrev contracts (k : Nine.Rates) (m E R : ℝ) (x : Species) :=
  Planes P (full k m x) (velocity k m E R x)

theorem use_plane (J : Robust.Form) (f : Species) (w d : ℝ)
    (a : tangent f ∧ 0 < w ∧ ∃ v, tangent v ∧ polar P f v = 0 ∧ d = planeSlope P J f v)
    (h : Planes P J f) :
    0 < w ∧ d < 0 := by
  obtain ⟨_,pw,v,hv,o,e⟩ := a
  exact ⟨pw,e.trans_lt (h.test v hv o)⟩

theorem gram_test (pos : coercive P) {u : Pair}
    (hu : u ∈ liftSet k m E R (pool E R)) (n : velocity k m E R u.1 ≠ 0)
    (h : Planes P (full k m u.1) (velocity k m E R u.1)) :
    0 < areaWeight P k m E R u ∧
      fderiv ℝ (areaWeight P k m E R) u (areaField k m E R u) < 0 := by
  have f := frame (k := k) (m := m) (E := E) (R := R) P pos (u := u) hu n
  refine use_plane P (full k m u.1) (velocity k m E R u.1) (areaWeight P k m E R u)
    (fderiv ℝ (areaWeight P k m E R) u (areaField k m E R u)) ?_ ?_
  · exact f
  · assumption

theorem strictly (x y : ℝ) {T : Prop} (j : 0 < x ∧ y < 0) : 0 < x ∧ y ≤ 0 ∧ (y = 0 → T) :=
  ⟨j.1,j.2.le,fun ez => (j.2.ne ez).elim⟩

theorem gram_safe (par : legal (k,m,E,R)) (pos : coercive P)
    (h : ∀ u ∈ liftSet k m E R (pool E R), velocity k m E R u.1 ≠ 0 →
      Planes P (full k m u.1) (velocity k m E R u.1)) :
    safe (k,m,E,R) := by
  have t := area_valid (k := k) (m := m) (E := E) (R := R) P
  refine moving_safe (W := areaWeight P k m E R) (i := 6) (r := 0) par t.1 t.2 (area_smooth P) ?_
  intro u hu n
  have l := gram_test (k := k) (m := m) (E := E) (R := R) P pos (u := u) hu n (h u hu n)
  exact strictly (areaWeight P k m E R u) (fderiv ℝ (areaWeight P k m E R) u (areaField k m E R u)) l

end Rim
#print axioms Rim.gram_safe
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
