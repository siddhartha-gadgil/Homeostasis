import NetCubeAffine
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Cube
open Coupled Coupled.Wide Profile

def valid (p : Species) (l d i n m o r y : ℝ) := ∀ v, 0 ≤ loss p l d i n m o r y v

theorem first (p : Species) (l d i n : ℝ) (v : Vec) :
    fees p l d i n v 0 = v 0 := by simp [fees,charge]

variable {l d i n o r y : ℝ}


set_option maxHeartbeats 3000000 in
theorem lineL (ht : l ∈ Icc (0:ℝ) 1)
    (a : valid p 0 d i n m o r y) (b : valid p 1 d i n m o r y) :
    valid p l d i n m o r y := by
  intro v
  apply (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (a v)) (mul_nonneg ht.1 (b v))).trans
  apply le_of_eq
  unfold loss
  simp only [← fees.eq_def]
  rw [alongL p l d i n]


  simp [pairing,motion,first]
  ring


set_option maxHeartbeats 3000000 in
theorem lineD (ht : d ∈ Icc (0:ℝ) 1)
    (a : valid p l 0 i n m o r y) (b : valid p l 1 i n m o r y) :
    valid p l d i n m o r y := by
  intro v
  apply (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (a v)) (mul_nonneg ht.1 (b v))).trans
  apply le_of_eq
  unfold loss
  simp only [← fees.eq_def]
  rw [alongD p l d i n]
  have e := fixedD p l 1 i n v

  simp [pairing,motion,e]
  ring


set_option maxHeartbeats 3000000 in
theorem lineI (ht : i ∈ Icc (0:ℝ) 1)
    (a : valid p l d 0 n m o r y) (b : valid p l d 1 n m o r y) :
    valid p l d i n m o r y := by
  intro v
  apply (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (a v)) (mul_nonneg ht.1 (b v))).trans
  apply le_of_eq
  unfold loss
  simp only [← fees.eq_def]
  rw [alongI p l d i n]

  generalize motion p l d m o r y v = u
  simp [pairing]
  ring


set_option maxHeartbeats 3000000 in
theorem lineN (ht : n ∈ Icc (0:ℝ) 1)
    (a : valid p l d i 0 m o r y) (b : valid p l d i 1 m o r y) :
    valid p l d i n m o r y := by
  intro v
  apply (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (a v)) (mul_nonneg ht.1 (b v))).trans
  apply le_of_eq
  unfold loss
  simp only [← fees.eq_def]
  rw [alongN p l d i n]

  generalize motion p l d m o r y v = u
  simp [pairing]
  ring

end Cube
end
end GlobalEnvZ.Crossing.Net
