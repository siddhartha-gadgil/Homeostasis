import NetPartitionLines
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace Partition
open Coupled Coupled.Wide Profile Cube

variable {t l d i n z M o r y : ℝ}

theorem region (hp : 0 < amount p) (hr : 0 ≤ r) (hy : 0 ≤ y) (le : r+y ≤ amount p)
    (h : corners p t l d i n z m M o) : valid p t l d i n z m M o r y := by
  obtain ⟨a,b,c⟩ := h
  intro v
  apply nonneg_of_mul_nonneg_right _ hp
  apply (add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr le) (a v))
    (mul_nonneg hr (b v))) (mul_nonneg hy (c v))).trans
  apply le_of_eq
  unfold loss
  generalize priceAt p t l d i n z v = u
  norm_num [pairing,motion,J,F,scaled]
  ring

theorem ray (hm : 0 < m) (hu : m ≤ M) (ho : 80*M ≤ o)
    (a : valid p t l d i n z 0 0 1 r y) (b : valid p t l d i n z 0 1 80 r y)
    (c : valid p t l d i n z 1 1 80 r y) : valid p t l d i n z m M o r y := by
  intro v
  apply (add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ho) (a v))
    (mul_nonneg (sub_nonneg.mpr hu) (b v))) (mul_nonneg hm.le (c v))).trans
  apply le_of_eq
  unfold loss
  generalize priceAt p t l d i n z v = u
  norm_num [pairing,motion,J,F,scaled]
  ring

theorem post_line (l i n z t c a : ℝ) (v q u : Vec) :
    let w := fun b => splice t (fixLast b c v q) (last l i n b v)
    (1-z)*(-pairing (w 0) u-a)+z*(-pairing (w 1) u-a) =
      -pairing (w z) u-a := by
  simp [fixLast,splice,last,RatioCube.Load.last,pairing]
  ring

theorem time (ht : z ∈ Icc (0:ℝ) 1)
    (a : valid p t l d i n 0 m M o r y) (b : valid p t l d i n 1 m M o r y) :
    valid p t l d i n z m M o r y := by
  intro v
  apply (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (a v)) (mul_nonneg ht.1 (b v))).trans
  apply le_of_eq
  exact post_line l i n z t (dual p l 5/nullDir p 5) (M/100000000*(v 5)^2) v
    (charge (weightsAt p l d i n) d i n v) (motion p t l d m M o r y v)

#print axioms time
end Partition
end
end GlobalEnvZ.Crossing.Net
