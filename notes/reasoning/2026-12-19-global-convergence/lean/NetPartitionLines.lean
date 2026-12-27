import NetPartitionAffine
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace Partition
open Coupled Coupled.Wide Profile Cube
theorem first (p : Species) (t l d i n z : ℝ) (v : Vec) :
    priceAt p t l d i n z v 0 = v 0 := by rfl

variable {t l d i n z M o r y : ℝ}


set_option maxHeartbeats 3000000 in
theorem lineL (ht : l ∈ Icc (0:ℝ) 1)
    (a : valid p t 0 d i n z m M o r y) (b : valid p t 1 d i n z m M o r y) :
    valid p t l d i n z m M o r y := by
  intro v
  apply (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (a v)) (mul_nonneg ht.1 (b v))).trans
  apply le_of_eq
  unfold loss
  rw [alongL p t l d i n z]


  simp [pairing,motion,first]
  ring


set_option maxHeartbeats 3000000 in
theorem lineD (ht : d ∈ Icc (0:ℝ) 1)
    (a : valid p t l 0 i n z m M o r y) (b : valid p t l 1 i n z m M o r y) :
    valid p t l d i n z m M o r y := by
  intro v
  apply (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (a v)) (mul_nonneg ht.1 (b v))).trans
  apply le_of_eq
  unfold loss
  rw [alongD p t l d i n z]
  have e := fixedD p t l 1 i n z v

  simp [pairing,motion,e]
  ring


set_option maxHeartbeats 3000000 in
theorem lineI (ht : i ∈ Icc (0:ℝ) 1)
    (a : valid p t l d 0 n z m M o r y) (b : valid p t l d 1 n z m M o r y) :
    valid p t l d i n z m M o r y := by
  intro v
  apply (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (a v)) (mul_nonneg ht.1 (b v))).trans
  apply le_of_eq
  unfold loss
  rw [alongI p t l d i n z]

  generalize motion p t l d m M o r y v = u
  simp [pairing]
  ring


set_option maxHeartbeats 3000000 in
theorem lineN (ht : n ∈ Icc (0:ℝ) 1)
    (a : valid p t l d i 0 z m M o r y) (b : valid p t l d i 1 z m M o r y) :
    valid p t l d i n z m M o r y := by
  intro v
  apply (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (a v)) (mul_nonneg ht.1 (b v))).trans
  apply le_of_eq
  unfold loss
  rw [alongN p t l d i n z]

  generalize motion p t l d m M o r y v = u
  simp [pairing]
  ring


end Partition
end
end GlobalEnvZ.Crossing.Net
