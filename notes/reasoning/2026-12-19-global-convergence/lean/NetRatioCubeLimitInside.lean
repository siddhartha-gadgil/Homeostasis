import NetRatioCubeLimitBox
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace RatioCube.Limit
open Coupled Coupled.Wide Profile Cube

variable {l d i n t M o r y : ℝ}

theorem region (hr : 0 ≤ r) (hy : 0 ≤ y) (le : r+y ≤ 800)
    (h : corners l d i n t m M o) : valid l d i n t m M o r y := by
  obtain ⟨a,b,c⟩ := h
  intro v
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 800 by norm_num)
  apply (add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr le) (a v))
    (mul_nonneg hr (b v))) (mul_nonneg hy (c v))).trans
  apply le_of_eq
  unfold loss
  generalize priceAt l d i n t v = u
  simp [pairing,motion]
  ring

theorem ray (hm : 0 < m) (hu : m ≤ M) (ho : 80*M ≤ o)
    (a : valid l d i n t 0 0 1 r y) (b : valid l d i n t 0 1 80 r y)
    (c : valid l d i n t 1 1 80 r y) : valid l d i n t m M o r y := by
  intro v
  apply (add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ho) (a v))
    (mul_nonneg (sub_nonneg.mpr hu) (b v))) (mul_nonneg hm.le (c v))).trans
  apply le_of_eq
  unfold loss
  generalize priceAt l d i n t v = u
  simp [pairing,motion]
  ring

def post (c t : ℝ) (v q w : Vec) : Vec :=
  ![v 0,q 1,q 2,w 3,w 4,(1-t)*(c*v 5)+t*w 5]

theorem post_line (c t a : ℝ) (v q w u : Vec) :
    (1-t)*(-pairing (post c 0 v q w) u-a)+t*(-pairing (post c 1 v q w) u-a) =
      -pairing (post c t v q w) u-a := by
  simp [post,pairing]
  ring

theorem time (ht : t ∈ Icc (0:ℝ) 1)
    (a : valid l d i n 0 m M o r y) (b : valid l d i n 1 m M o r y) :
    valid l d i n t m M o r y := by
  intro v
  apply (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (a v)) (mul_nonneg ht.1 (b v))).trans
  apply le_of_eq
  exact post_line (tail l).w t (M/100000000*(v 5)^2) v (charge (weightsAt l d i n) d i n v)
    (charge (tail l) d i n v) (motion l d m M o r y v)

theorem inside (pt : t ∈ Icc (0:ℝ) 1) (hr : 0 ≤ r) (hy : 0 ≤ y) (le : r+y ≤ 800)
    (hm : 0 < m) (hu : m ≤ M) (ho : 80*M ≤ o)
    (hl : l ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1)
    (hi : i ∈ Icc (0:ℝ) 1) (hn : n ∈ Icc (0:ℝ) 1) :
    valid l d i n t m M o r y := by
  have az (x : ℝ) (hx : x ∈ ({0,1} : Set ℝ)) (z : ℝ) (hz : z ∈ ({0,1} : Set ℝ))
      (w : ℝ) (hw : w ∈ ({0,1} : Set ℝ)) (u : ℝ) (ht : u ∈ ({0,1} : Set ℝ)) :
      valid x z w u t m M o r y := by
    obtain ⟨a,b,c⟩ := box0 hx hz hw ht
    obtain ⟨a',b',c'⟩ := box1 hx hz hw ht
    exact time pt (ray hm hu ho (region hr hy le a) (region hr hy le b) (region hr hy le c))
      (ray hm hu ho (region hr hy le a') (region hr hy le b') (region hr hy le c'))
  apply lineL hl <;> apply lineD hd <;> apply lineI hi <;> apply lineN hn <;>
    apply az <;> simp

#print axioms inside
end RatioCube.Limit
end
end GlobalEnvZ.Crossing.Net
