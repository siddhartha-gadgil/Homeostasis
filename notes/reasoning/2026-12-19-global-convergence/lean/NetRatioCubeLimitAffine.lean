import NetRatioCubeLimit
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace RatioCube.Limit
open Coupled Coupled.Wide Profile Cube
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem alongL (l d i n z : ℝ) (v : Vec) :
    priceAt l d i n z v =
      (1-l) • priceAt 0 d i n z v + l • priceAt 1 d i n z v := by
  unfold priceAt weightsAt
  generalize axis = u

  ext j
  fin_cases j <;> simp [tail,charge,retune,seed,lerp,dual] <;> ring


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem alongD (l d i n z : ℝ) (v : Vec) :
    priceAt l d i n z v =
      (1-d) • priceAt l 0 i n z v + d • priceAt l 1 i n z v := by
  unfold priceAt weightsAt
  generalize axis = u
  generalize dual l = a
  ext j
  fin_cases j <;> simp [tail,charge,retune,seed,lerp] <;> ring


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem alongI (l d i n z : ℝ) (v : Vec) :
    priceAt l d i n z v =
      (1-i) • priceAt l d 0 n z v + i • priceAt l d 1 n z v := by
  unfold priceAt weightsAt
  generalize axis = u
  generalize dual l = a
  ext j
  fin_cases j <;> simp [tail,charge,retune,seed,lerp] <;> ring


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem alongN (l d i n z : ℝ) (v : Vec) :
    priceAt l d i n z v =
      (1-n) • priceAt l d i 0 z v + n • priceAt l d i 1 z v := by
  unfold priceAt weightsAt
  generalize axis = u
  generalize dual l = a
  ext j
  fin_cases j <;> simp [tail,charge,retune,seed,lerp] <;> ring

theorem fixedD (l d i n z : ℝ) (v : Vec) :
    priceAt l d i n z v 1 = priceAt l 0 i n z v 1 := by
  simp [priceAt,charge,weightsAt,retune,seed]

#print axioms alongL
#print axioms alongD
#print axioms alongI
#print axioms alongN

def valid (l d i n z m M o r y : ℝ) := ∀ v, 0 ≤ loss l d i n z m M o r y v

theorem first (l d i n z : ℝ) (v : Vec) :
    priceAt l d i n z v 0 = v 0 := by simp [priceAt]

variable {l d i n z M o r y : ℝ}


set_option maxHeartbeats 3000000 in
theorem lineL (ht : l ∈ Icc (0:ℝ) 1)
    (a : valid 0 d i n z m M o r y) (b : valid 1 d i n z m M o r y) :
    valid l d i n z m M o r y := by
  intro v
  apply (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (a v)) (mul_nonneg ht.1 (b v))).trans
  apply le_of_eq
  unfold loss
  rw [alongL l d i n z]


  simp [pairing,motion,first]
  ring


set_option maxHeartbeats 3000000 in
theorem lineD (ht : d ∈ Icc (0:ℝ) 1)
    (a : valid l 0 i n z m M o r y) (b : valid l 1 i n z m M o r y) :
    valid l d i n z m M o r y := by
  intro v
  apply (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (a v)) (mul_nonneg ht.1 (b v))).trans
  apply le_of_eq
  unfold loss
  rw [alongD l d i n z]
  have e := fixedD l 1 i n z v

  simp [pairing,motion,e]
  ring


set_option maxHeartbeats 3000000 in
theorem lineI (ht : i ∈ Icc (0:ℝ) 1)
    (a : valid l d 0 n z m M o r y) (b : valid l d 1 n z m M o r y) :
    valid l d i n z m M o r y := by
  intro v
  apply (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (a v)) (mul_nonneg ht.1 (b v))).trans
  apply le_of_eq
  unfold loss
  rw [alongI l d i n z]

  generalize motion l d m M o r y v = u
  simp [pairing]
  ring


set_option maxHeartbeats 3000000 in
theorem lineN (ht : n ∈ Icc (0:ℝ) 1)
    (a : valid l d i 0 z m M o r y) (b : valid l d i 1 z m M o r y) :
    valid l d i n z m M o r y := by
  intro v
  apply (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (a v)) (mul_nonneg ht.1 (b v))).trans
  apply le_of_eq
  unfold loss
  rw [alongN l d i n z]

  generalize motion l d m M o r y v = u
  simp [pairing]
  ring

end RatioCube.Limit
end
end GlobalEnvZ.Crossing.Net
