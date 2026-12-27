import NetCubeExcess
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Cube
open Coupled Coupled.Wide Profile

namespace Excess

theorem alongL (p : Species) (l d i n : ℝ) (v : Vec) :
    fees p l d i n v =
      (1-l) • fees p 0 d i n v + l • fees p 1 d i n v := by
  unfold fees
  rw [Cube.alongL p l d i n]
  ext j
  fin_cases j <;> simp [charge,tailWeights,lerp] <;> ring


theorem alongD (p : Species) (l d i n : ℝ) (v : Vec) :
    fees p l d i n v =
      (1-d) • fees p l 0 i n v + d • fees p l 1 i n v := by
  unfold fees
  rw [Cube.alongD p l d i n]
  ext j
  fin_cases j <;> simp [charge,tailWeights,lerp] <;> ring


theorem alongI (p : Species) (l d i n : ℝ) (v : Vec) :
    fees p l d i n v =
      (1-i) • fees p l d 0 n v + i • fees p l d 1 n v := by
  unfold fees
  rw [Cube.alongI p l d i n]
  ext j
  fin_cases j <;> simp [charge,tailWeights,lerp] <;> ring


theorem alongN (p : Species) (l d i n : ℝ) (v : Vec) :
    fees p l d i n v =
      (1-n) • fees p l d i 0 v + n • fees p l d i 1 v := by
  unfold fees
  rw [Cube.alongN p l d i n]
  ext j
  fin_cases j <;> simp [charge,tailWeights,lerp] <;> ring

theorem fixedD (p : Species) (l d i n : ℝ) (v : Vec) :
    fees p l d i n v 1 = fees p l 0 i n v 1 := by
  simp [fees,Cube.fees,charge,weightsAt,retune,seed]



#print axioms fixedD
end Excess
end Cube
end
end GlobalEnvZ.Crossing.Net
