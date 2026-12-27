import NetClosedProfileMargin
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace ClosedProfile
open Coupled Coupled.Wide Profile Cube Partition
variable {t l d i n z M o r y : ℝ}

def Hard (p : Species) (t l d i n z m M o r y : ℝ) :=
  ∀ v : Vec, v ≠ 0 → 0 < Partition.loss p t l d i n z m M o r y v

set_option maxHeartbeats 3000000 in
theorem lineD (ht : d ∈ Ico (0:ℝ) 1)
    (a : Hard p t l 0 i n z m M o r y) (b : Partition.valid p t l 1 i n z m M o r y) :
    Hard p t l d i n z m M o r y := by
  intro v hv
  apply lt_of_lt_of_le (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) (a v hv)) (mul_nonneg ht.1 (b v)))
  apply le_of_eq
  unfold Partition.loss
  rw [alongD p t l d i n z]
  have e := fixedD p t l 1 i n z v

  simp [pairing,Partition.motion,e]
  ring


set_option maxHeartbeats 3000000 in
theorem lineI (ht : i ∈ Ico (0:ℝ) 1)
    (a : Hard p t l d 0 n z m M o r y) (b : Partition.valid p t l d 1 n z m M o r y) :
    Hard p t l d i n z m M o r y := by
  intro v hv
  apply lt_of_lt_of_le (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) (a v hv)) (mul_nonneg ht.1 (b v)))
  apply le_of_eq
  unfold Partition.loss
  rw [alongI p t l d i n z]

  generalize Partition.motion p t l d m M o r y v = u
  simp [pairing]
  ring


set_option maxHeartbeats 3000000 in
theorem lineN (ht : n ∈ Ico (0:ℝ) 1)
    (a : Hard p t l d i 0 z m M o r y) (b : Partition.valid p t l d i 1 z m M o r y) :
    Hard p t l d i n z m M o r y := by
  intro v hv
  apply lt_of_lt_of_le (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) (a v hv)) (mul_nonneg ht.1 (b v)))
  apply le_of_eq
  unfold Partition.loss
  rw [alongN p t l d i n z]

  generalize Partition.motion p t l d m M o r y v = u
  simp [pairing]
  ring


theorem lineZ (ht : z ∈ Ioc (0:ℝ) 1)
    (a : Partition.valid p t l d i n 0 m M o r y) (b : Hard p t l d i n 1 m M o r y) :
    Hard p t l d i n z m M o r y := by
  intro v hv
  apply lt_of_lt_of_le (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (a v)) (mul_pos ht.1 (b v hv)))
  apply le_of_eq
  exact Partition.post_line l i n z t (Partition.dual p l 5/nullDir p 5) (M/100000000*(v 5)^2) v
    (charge (Partition.weightsAt p l d i n) d i n v) (Partition.motion p t l d m M o r y v)

#print axioms lineZ
end ClosedProfile
end
end GlobalEnvZ.Crossing.Net
