import NetCubeExcessRule
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Cube
open Coupled Coupled.Wide Profile

namespace Excess
set_option maxHeartbeats 1200000 in
theorem lift (hp : ∀ j, 0 < p j) {b o l d i n r y : ℝ} (hb : p 3 ≤ b)
    (hm : 0 < m) (ho : 0 < o)
    (q : Cube.valid p l d i n m o (r*p 3/b) y) (w : valid p l d i n m o (r*p 3/b) y)
    (v : Vec) :
    0 ≤ -pairing (charge (price p l d i n m o b) d i n v)
        (Cube.motion (raise p b) l d m o r y v) - m/100000000*(v 5)^2 := by
  unfold price
  rw [motion_raise hp hb hm ho,mix_rule]
  have e := rule p l d i n m o (r*p 3/b) y v (Cube.fees p l d i n v) (extra p m o b)
  exact combine (extra_spec hp hb hm ho).1 e (q v) (w v)

#print axioms lift
end Excess
end Cube
end
end GlobalEnvZ.Crossing.Net
