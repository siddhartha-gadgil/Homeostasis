import NetPartitionRegion
import NetPartitionBoxes
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace Partition
open Coupled Coupled.Wide Profile Cube
variable {t l d i n z0 M o r y : ℝ}

theorem endpoints (hp : 0 < amount p) (ok : boxes p) (ht0 : t ∈ ({0,1} : Set ℝ)) (pt : z0 ∈ Icc (0:ℝ) 1) (hr : 0 ≤ r) (hy : 0 ≤ y) (le : r+y ≤ amount p)
    (hm : 0 < m) (hu : m ≤ M) (ho : 80*M ≤ o)
    (hl : l ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1)
    (hi : i ∈ Icc (0:ℝ) 1) (hn : n ∈ Icc (0:ℝ) 1) :
    valid p t l d i n z0 m M o r y := by
  have az (x : ℝ) (hx : x ∈ ({0,1} : Set ℝ)) (z : ℝ) (hz : z ∈ ({0,1} : Set ℝ))
      (w : ℝ) (hw : w ∈ ({0,1} : Set ℝ)) (u : ℝ) (ht : u ∈ ({0,1} : Set ℝ)) :
      valid p t x z w u z0 m M o r y := by
    obtain ⟨a,b,c⟩ := (ok t ht0 x hx z hz w hw u ht).1
    obtain ⟨a',b',c'⟩ := (ok t ht0 x hx z hz w hw u ht).2
    exact time pt (ray hm hu ho (region hp hr hy le a) (region hp hr hy le b) (region hp hr hy le c))
      (ray hm hu ho (region hp hr hy le a') (region hp hr hy le b') (region hp hr hy le c'))
  apply lineL hl <;> apply lineD hd <;> apply lineI hi <;> apply lineN hn <;>
    apply az <;> simp

#print axioms endpoints

theorem mix_eq (p : Species) (t l d m M o r y : ℝ) (v q w : Vec) :
    let f := fun a => -pairing (splice a q w) (motion p a l d m M o r y v)-M/100000000*(v 5)^2
    (1-t)*f 0+t*f 1 = f t := by
  simp [pairing,splice,motion]
  ring

theorem line_t (ht : t ∈ Icc (0:ℝ) 1)
    (a : valid p 0 l d i n z0 m M o r y) (b : valid p 1 l d i n z0 m M o r y) :
    valid p t l d i n z0 m M o r y := by
  intro v
  apply (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (a v)) (mul_nonneg ht.1 (b v))).trans
  apply le_of_eq
  exact mix_eq p t l d m M o r y v (fee p l d i n z0 v) (last l i n z0 v)

#print axioms line_t
end Partition
end
end GlobalEnvZ.Crossing.Net
