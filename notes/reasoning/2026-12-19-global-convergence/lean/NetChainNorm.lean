import NetLinear
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
local notation "Obs" => C(pool E R,ℝ)

theorem sensor_rows (st : Stationary k m μ) (hp : Growth.PositiveSteady k m E R p) :
    let X := dev E R p stock
    let Y := dev E R p mid
    let U := dev E R p total
    let H := dev E R p (pick 7)
    let C := dev E R p (pick 5)
    ((k 0+k 1+m)*rms μ X^2 = k 0*avg μ (X*H)+k 1*avg μ (X*Y)) ∧
    ((k 2+k 3+m)*rms μ Y^2 = k 2*avg μ (Y*X)+k 3*avg μ (Y*U)+k 7*avg μ (Y*C)) ∧
    (k 4+m)*rms μ U^2 = k 4*avg μ (U*Y)+k 7*avg μ (U*C) := by
  intro X Y U H C
  have row (x : pool E R) : Chain k m 0 (x.val-p) (velocity k m E R x.val) := by
    simpa using shift k m E R 1 0 x.val p hp
  have a := linear_balance st p stock
    (k 0 • (X*H)+k 1 • (X*Y)-(k 0+k 1+m) • (X*X)) (by
      intro x
      change k 0*(Net.X (x.val-p)*(x.val-p) 7)+k 1*(Net.X (x.val-p)*Net.Y (x.val-p))-
        (k 0+k 1+m)*(Net.X (x.val-p)*Net.X (x.val-p)) =
        Net.X (x.val-p)*Net.X (velocity k m E R x.val)
      rw [(row x).first]; ring)
  have b := linear_balance st p mid
    (k 2 • (Y*X)+k 3 • (Y*U)+k 7 • (Y*C)-(k 2+k 3+m) • (Y*Y)) (by
      intro x
      let z := x.val-p
      change k 2*(Net.Y z*Net.X z)+k 3*(Net.Y z*Net.U z)+k 7*(Net.Y z*z 5)-
        (k 2+k 3+m)*(Net.Y z*Net.Y z) = Net.Y z*Net.Y (velocity k m E R x.val)
      rw [(row x).middle]; unfold z; ring)
  have c := linear_balance st p total
    (k 4 • (U*Y)+k 7 • (U*C)-(k 4+m) • (U*U)) (by
      intro x
      let z := x.val-p
      change k 4*(Net.U z*Net.Y z)+k 7*(Net.U z*z 5)-
        (k 4+m)*(Net.U z*Net.U z) = Net.U z*Net.U (velocity k m E R x.val)
      rw [(row x).last]; unfold z; ring)
  simp only [map_sub,map_add,map_smul,smul_eq_mul,rms_sq] at a b c
  exact ⟨(sub_eq_zero.mp a).symm,(sub_eq_zero.mp b).symm,(sub_eq_zero.mp c).symm⟩

#print axioms sensor_rows
end
end GlobalEnvZ.Crossing.Net
