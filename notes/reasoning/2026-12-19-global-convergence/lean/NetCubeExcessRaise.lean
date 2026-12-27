import NetCubeExcessAround
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Cube
open Coupled Coupled.Wide Profile

namespace Excess

def raise (p : Species) (b : ℝ) : Species := ![p 0,p 1,p 2,b,p 4,p 5,p 6,p 7]

def flux (p : Species) (m o : ℝ) :=
  (o*p 7+m*(p 6+p 7+p 3+p 5))/p 2

def extra (p : Species) (m o b : ℝ) := (m*(b-p 3)/p 2)/(flux p m o+m)

theorem raise_pos (hp : ∀ j, 0 < p j) {b : ℝ} (hb : p 3 ≤ b) : ∀ j, 0 < raise p b j := by
  intro j
  fin_cases j <;> simp [raise] <;> first | exact hp _ | exact (hp 3).trans_le hb

theorem extra_spec (hp : ∀ j, 0 < p j) {b o : ℝ} (hb : p 3 ≤ b) (hm : 0 < m)
    (ho : 0 < o) : 0 ≤ extra p m o b ∧
    flux (raise p b) m o = flux p m o + extra p m o b*(flux p m o+m) := by
  have hf : 0 < flux p m o := div_pos (add_pos (mul_pos ho (hp 7))
    (mul_pos hm (add_pos (add_pos (add_pos (hp 6) (hp 7)) (hp 3)) (hp 5)))) (hp 2)
  unfold extra
  constructor
  · exact div_nonneg (div_nonneg (mul_nonneg hm.le (sub_nonneg.mpr hb)) (hp 2).le)
      (add_pos hf hm).le
  rw [div_mul_cancel₀ _ (add_pos hf hm).ne']
  simp [flux,raise]
  ring

theorem shrink (hp : ∀ j, 0 < p j) {b r y : ℝ} (hb : p 3 ≤ b)
    (hr : 0 ≤ r) (le : r+y ≤ amount p) :
    0 ≤ r*p 3/b ∧ r*p 3/b+y ≤ amount p := by
  have pb := (hp 3).trans_le hb
  exact ⟨div_nonneg (mul_nonneg hr (hp 3).le) pb.le,
    (add_le_add_left ((div_le_iff₀ pb).mpr (mul_le_mul_of_nonneg_left hb hr)) y).trans le⟩

def inc (d : ℝ) (p : Species) (v : Vec) : Vec :=
  ![0,p 2/p 1*(v 0-v 1)+d*(v 2-v 1),v 1-v 2,0,0,0]

set_option maxHeartbeats 2000000 in
theorem motion_raise (hp : ∀ j, 0 < p j) {b o : ℝ} (hb : p 3 ≤ b) (hm : 0 < m)
    (ho : 0 < o) (l d r y : ℝ) (v : Vec) :
    Cube.motion (raise p b) l d m o r y v =
    Cube.motion p l d m o (r*p 3/b) y v +
      (extra p m o b*(flux p m o+m)) • inc d p v := by
  have hb' := (hp 3).trans_le hb
  have hp3 := hp 3
  have hp4 := hp 4
  have hp5 := hp 5
  have e := (extra_spec hp hb hm ho).2
  unfold Cube.motion
  simp only [← flux.eq_def,e]
  ext j
  fin_cases j <;> simp [raise,inc] <;> ring_nf
  field_simp
  ring

#print axioms motion_raise
end Excess
end Cube
end
end GlobalEnvZ.Crossing.Net
