import NetPartitionVertex
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace Partition
open Coupled Coupled.Wide Profile Cube
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem alongL (p : Species) (t l d i n z : ℝ) (v : Vec) :
    priceAt p t l d i n z v =
      (1-l) • priceAt p t 0 d i n z v + l • priceAt p t 1 d i n z v := by
  unfold priceAt fee weightsAt
  generalize nullDir p = u

  ext j
  fin_cases j <;> simp [splice,last,RatioCube.Load.last,RatioCube.Limit.tail,fixLast,charge,retune,RatioCube.seed,lerp,dual,Wide.left] <;> ring


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem alongD (p : Species) (t l d i n z : ℝ) (v : Vec) :
    priceAt p t l d i n z v =
      (1-d) • priceAt p t l 0 i n z v + d • priceAt p t l 1 i n z v := by
  unfold priceAt fee weightsAt
  generalize nullDir p = u
  generalize dual p l = a
  ext j
  fin_cases j <;> simp [splice,last,RatioCube.Load.last,RatioCube.Limit.tail,fixLast,charge,retune,RatioCube.seed,lerp] <;> ring


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem alongI (p : Species) (t l d i n z : ℝ) (v : Vec) :
    priceAt p t l d i n z v =
      (1-i) • priceAt p t l d 0 n z v + i • priceAt p t l d 1 n z v := by
  unfold priceAt fee weightsAt
  generalize nullDir p = u
  generalize dual p l = a
  ext j
  fin_cases j <;> simp [splice,last,RatioCube.Load.last,RatioCube.Limit.tail,fixLast,charge,retune,RatioCube.seed,lerp] <;> ring


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem alongN (p : Species) (t l d i n z : ℝ) (v : Vec) :
    priceAt p t l d i n z v =
      (1-n) • priceAt p t l d i 0 z v + n • priceAt p t l d i 1 z v := by
  unfold priceAt fee weightsAt
  generalize nullDir p = u
  generalize dual p l = a
  ext j
  fin_cases j <;> simp [splice,last,RatioCube.Load.last,RatioCube.Limit.tail,fixLast,charge,retune,RatioCube.seed,lerp] <;> ring

theorem fixedD (p : Species) (t l d i n z : ℝ) (v : Vec) :
    priceAt p t l d i n z v 1 = priceAt p t l 0 i n z v 1 := by
  simp [priceAt,splice,fee,fixLast,charge,weightsAt,retune,RatioCube.seed]

#print axioms alongL
#print axioms alongD
#print axioms alongI
#print axioms alongN


end Partition
end
end GlobalEnvZ.Crossing.Net
