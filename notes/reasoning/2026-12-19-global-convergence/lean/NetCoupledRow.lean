import NetCoupledRay
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Coupled

open Profile

def family (m A o : ℝ) := build sample m A m m m o

set_option maxHeartbeats 2500000 in
theorem rows (m A o : ℝ) (hx : x ∈ pool 22 800) :
    let z := x-sample
    let v := velocity (family m A o) m 22 800 x
    let J := (o+200*m)/3
    let F := (o+213*m)/5
    X v = (A+2*m)/2*(Y z-X z)+A*z 7-(A+m)*X z ∧
    Y v = (F+2*m)*5/2*(X z-Y z)+m*(U z-Y z)+J*z 5-m*Y z ∧
    U v = F*(Y z-U z)+J*z 5-m*U z ∧
    v 5 = (J+2*m)/1990*(-x 4*(U z+z 5)-10*(V z+z 5))-(J+2*m)*z 5 ∧
    v 7 = (o+2*m)/199*(x 6*(X z-z 7)+V z-z 7)-(o+2*m)*z 7 ∧
    V v = J*z 5-o*z 7-m*V z := by
  have te : x 0+x 1+x 2+x 3+x 5+x 7 = 22 := congrFun hx.2 0
  have tr : x 4+x 5+x 6+x 7 = 800 := congrFun hx.2 1
  have e : x 3 = 22-x 0-x 1-x 2-x 5-x 7 := by linarith
  have r : x 4 = 800-x 5-x 6-x 7 := by linarith
  norm_num [U,Y,X,V,velocity,envz_field,family,build,sample,e,r]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

def ratio (A m : ℝ) := A/(A+m)

set_option maxHeartbeats 1000000 in
theorem row {A o : ℝ} (hm : 0 < m) (ha : 0 < A) (ho : 80*m ≤ o)
    (hx : x ∈ pool 22 800) :
    let z := x-sample
    let v := velocity (family m A o) m 22 800 x
    o/(A+m)*(X z*X v) + work (blend (ratio A m)) (Y z) (U z) (z 5) (z 7)
      (V z) (Y v) (U v) (v 5) (v 7) (V v) + m/100000*(V z*V z) ≤ 0 := by
  intro z v
  have hl : ratio A m ∈ Icc (0:ℝ) 1 :=
    ⟨(div_pos ha (add_pos ha hm)).le, (div_le_one (add_pos ha hm)).mpr (by linarith)⟩
  have tr : x 4+x 5+x 6+x 7 = 800 := congrFun hx.2 1
  have nn : ∀ i, 0 ≤ x i := hx.1
  have a := all_corners (nn 4) (nn 6) (by linarith only [tr,nn 5,nn 7]) hm ho hl
    (X z) (Y z) (U z) (z 5) (z 7) (V z)
  obtain ⟨ex,ey,eu,ec,eh,ev⟩ := rows m A o hx
  have id : o/(A+m)*(X z*X v) =
      o*X z*((1-ratio A m/2)*(Y z-X z)+ratio A m*z 7-X z) := by
    rw [ex]
    unfold ratio
    field_simp
    ring
  rw [id]
  unfold v
  rw [ey,eu,ec,eh,ev]
  unfold diss at a
  dsimp only at a
  linarith only [a]

#print axioms row
end Coupled
end
end GlobalEnvZ.Crossing.Net
