import NetSlowCoreBoundaryHexMatrix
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

abbrev Six := Fin 6 → ℝ

def coord (x : Species) : Six := ![x 0,x 2,x 3-x 4-x 6-x 7,x 6,x 7,x 3]
def wedge (f v : Six) : Minor := ![
  f 0*v 1-f 1*v 0,
  f 0*v 2-f 2*v 0,
  f 0*v 3-f 3*v 0,
  f 0*v 4-f 4*v 0,
  f 1*v 2-f 2*v 1,
  f 1*v 3-f 3*v 1,
  f 1*v 4-f 4*v 1,
  f 2*v 3-f 3*v 2,
  f 2*v 4-f 4*v 2,
  f 3*v 4-f 4*v 3,
  f 5*v 0-f 0*v 5,
  f 5*v 1-f 1*v 5,
  f 5*v 2-f 2*v 5,
  f 5*v 3-f 3*v 5,
  f 5*v 4-f 4*v 5]

def minors (u : Pair) := wedge (coord u.1) (coord u.2)

theorem coord_zero {x : Species} (h : envzCons x = 0) (e : coord x = 0) : x = 0 := by
  have a : x 0+x 1+x 2+x 3+x 5+x 7 = 0 := congrFun h 0
  have b : x 4+x 5+x 6+x 7 = 0 := congrFun h 1
  have c (i) := congrFun e i
  have d := And.intro (c 0) (And.intro (c 1) (And.intro (c 2) (And.intro (c 3) (And.intro (c 4) (c 5)))))
  simp [coord] at d
  ext i
  fin_cases i <;> simp <;> linarith

set_option maxHeartbeats 1400000 in
theorem wedge_zero {f v : Six} (h : wedge f v = 0) (i j : Fin 6) :
    f i * v j = f j * v i := by
  have t (i) := congrFun h i
  have a0 := t 0
  have a1 := t 1
  have a2 := t 2
  have a3 := t 3
  have a4 := t 4
  have a5 := t 5
  have a6 := t 6
  have a7 := t 7
  have a8 := t 8
  have a9 := t 9
  have a10 := t 10
  have a11 := t 11
  have a12 := t 12
  have a13 := t 13
  have a14 := t 14
  simp [wedge] at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
  fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem minors_ne {u : Pair} (h : freePair u) : minors u ≠ 0 := by
  intro e
  have n : coord u.1 ≠ 0 := fun q => h.1.2 (coord_zero h.1.1 q)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp n
  let c := coord u.2 i / coord u.1 i
  apply h.2.2 c
  apply sub_eq_zero.mp
  apply coord_zero (by simp [h.1.1,h.2.1])
  have l : coord (u.2-c • u.1) = coord u.2 - c • coord u.1 := by
    ext j
    fin_cases j <;> simp [coord,smul_eq_mul]; ring
  rw [l]
  ext j
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,c]
  change coord u.1 i ≠ 0 at hi
  field_simp
  linarith only [wedge_zero (f := coord u.1) (v := coord u.2) e i j]

end Hex
end Rim
#print axioms Rim.Hex.minors_ne
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
