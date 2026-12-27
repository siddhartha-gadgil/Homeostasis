import NetCube
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Cube
open Coupled Coupled.Wide Profile

def fees (p : Species) (l d i n : ℝ) (v : Vec) :=
  charge (weightsAt p l d i n) d i n v

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem alongL (p : Species) (l d i n : ℝ) (v : Vec) :
    fees p l d i n v =
      (1-l) • fees p 0 d i n v + l • fees p 1 d i n v := by
  unfold fees weightsAt
  generalize nullDir p = u

  ext j
  fin_cases j <;> simp [charge,retune,seed,lerp,Wide.left] <;> ring


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem alongD (p : Species) (l d i n : ℝ) (v : Vec) :
    fees p l d i n v =
      (1-d) • fees p l 0 i n v + d • fees p l 1 i n v := by
  unfold fees weightsAt
  generalize nullDir p = u
  generalize Wide.left p l = a
  ext j
  fin_cases j <;> simp [charge,retune,seed,lerp] <;> ring


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem alongI (p : Species) (l d i n : ℝ) (v : Vec) :
    fees p l d i n v =
      (1-i) • fees p l d 0 n v + i • fees p l d 1 n v := by
  unfold fees weightsAt
  generalize nullDir p = u
  generalize Wide.left p l = a
  ext j
  fin_cases j <;> simp [charge,retune,seed,lerp] <;> ring


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem alongN (p : Species) (l d i n : ℝ) (v : Vec) :
    fees p l d i n v =
      (1-n) • fees p l d i 0 v + n • fees p l d i 1 v := by
  unfold fees weightsAt
  generalize nullDir p = u
  generalize Wide.left p l = a
  ext j
  fin_cases j <;> simp [charge,retune,seed,lerp] <;> ring

theorem fixedD (p : Species) (l d i n : ℝ) (v : Vec) :
    fees p l d i n v 1 = fees p l 0 i n v 1 := by
  simp [fees,charge,weightsAt,retune,seed]

#print axioms alongL
#print axioms alongD
#print axioms alongI
#print axioms alongN
end Cube
end
end GlobalEnvZ.Crossing.Net
