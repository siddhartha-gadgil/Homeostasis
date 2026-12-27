import NetCubeLines
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Cube
open Coupled Coupled.Wide Profile

variable {l d i n o r y : ℝ}

def tested (l d i n m o r y : ℝ) (p : Species) :=
  valid p l d i n m o (r*amount p) (y*amount p)

theorem region (pr : 0 < amount p) (hr : 0 ≤ r) (hy : 0 ≤ y) (le : r+y ≤ amount p)
    (a : tested l d i n m o 0 0 p) (b : tested l d i n m o 1 0 p)
    (c : tested l d i n m o 0 1 p) : valid p l d i n m o r y := by
  intro v
  apply nonneg_of_mul_nonneg_right _ pr
  apply (add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr le) (a v))
    (mul_nonneg hr (b v))) (mul_nonneg hy (c v))).trans
  apply le_of_eq
  unfold loss
  generalize charge (weightsAt p l d i n) d i n v = u
  simp [pairing,motion]
  ring

theorem ray (hm : 0 < m) (ho : 80*m ≤ o)
    (a : valid p l d i n 0 1 r y) (b : valid p l d i n 1 80 r y) :
    valid p l d i n m o r y := by
  intro v
  apply (add_nonneg (mul_nonneg (sub_nonneg.mpr ho) (a v)) (mul_nonneg hm.le (b v))).trans
  apply le_of_eq
  unfold loss
  generalize charge (weightsAt p l d i n) d i n v = u
  simp [pairing,motion]
  ring

def box (p : Species) :=
  ∀ l ∈ ({0,1} : Set ℝ), ∀ d ∈ ({0,1} : Set ℝ),
  ∀ i ∈ ({0,1} : Set ℝ), ∀ n ∈ ({0,1} : Set ℝ),
    tested l d i n 0 1 0 0 p ∧ tested l d i n 0 1 1 0 p ∧ tested l d i n 0 1 0 1 p ∧
    tested l d i n 1 80 0 0 p ∧ tested l d i n 1 80 1 0 p ∧ tested l d i n 1 80 0 1 p

theorem inside (pr : 0 < amount p) (hr : 0 ≤ r) (hy : 0 ≤ y) (le : r+y ≤ amount p)
    (hm : 0 < m) (ho : 80*m ≤ o) (h : box p)
    (hl : l ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1)
    (hi : i ∈ Icc (0:ℝ) 1) (hn : n ∈ Icc (0:ℝ) 1) :
    valid p l d i n m o r y := by
  have az (x : ℝ) (hx : x ∈ ({0,1} : Set ℝ)) (z : ℝ) (hz : z ∈ ({0,1} : Set ℝ))
      (w : ℝ) (hw : w ∈ ({0,1} : Set ℝ)) (u : ℝ) (hu : u ∈ ({0,1} : Set ℝ)) :
      valid p x z w u m o r y := by
    obtain ⟨a,b,c,e,f,g⟩ := h x hx z hz w hw u hu
    exact ray hm ho (region pr hr hy le a b c) (region pr hr hy le e f g)
  apply lineL hl <;> apply lineD hd <;> apply lineI hi <;> apply lineN hn <;>
    apply az <;> simp

#print axioms inside
end Cube
end
end GlobalEnvZ.Crossing.Net
