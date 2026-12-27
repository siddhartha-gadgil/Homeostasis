import NetEliminate
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Both
variable {b k : ℝ}
local notation "K" => rates b k
local notation "SteadyAt" => Growth.PositiveSteady K 1 3.2 500 p
set_option maxHeartbeats 1600000 in
theorem tiny_corner {u v : ℝ} (hu : u = 0 ∨ u = 200) (hv : v = 0 ∨ v = 2)
    (X Y U C H : ℝ) : 0 ≤ slow 1000 4 4 u 10 0 v X Y U C H := by
  unfold slow
  apply eliminate
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> norm_num [Test]

theorem tiny {u v : ℝ} (lu : 0 ≤ u) (uu : u ≤ 200) (lv : 0 ≤ v) (uv : v ≤ 2)
    (X Y U C H : ℝ) : 0 ≤ slow 1000 4 4 u 10 0 v X Y U C H := by
  have row (v : ℝ) (hv : v = 0 ∨ v = 2) : 0 ≤ slow 1000 4 4 u 10 0 v X Y U C H := by
    have l := mul_nonneg (sub_nonneg.mpr uu) (tiny_corner (Or.inl rfl) hv X Y U C H)
    have t := mul_nonneg (sub_nonneg.mpr lu) (tiny_corner (Or.inr rfl) hv X Y U C H)
    norm_num [slow] at l t ⊢
    linarith only [l,t]
  have l := mul_nonneg (sub_nonneg.mpr uv) (row 0 (Or.inl rfl))
  have t := mul_nonneg lv (row 2 (Or.inr rfl))
  norm_num [slow] at l t ⊢
  linarith only [l,t]
set_option maxHeartbeats 1600000 in
theorem middle_corner {u v : ℝ} (hu : u = 0 ∨ u = 5) (hv : v = 0 ∨ v = 300)
    (X Y U C H : ℝ) : 0 ≤ slow 18000 90 75 100 u 100 v X Y U C H := by
  unfold slow
  apply eliminate
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> norm_num [Test]

theorem middle {u v : ℝ} (lu : 0 ≤ u) (uu : u ≤ 5) (lv : 0 ≤ v) (uv : v ≤ 300)
    (X Y U C H : ℝ) : 0 ≤ slow 18000 90 75 100 u 100 v X Y U C H := by
  have row (v : ℝ) (hv : v = 0 ∨ v = 300) : 0 ≤ slow 18000 90 75 100 u 100 v X Y U C H := by
    have l := mul_nonneg (sub_nonneg.mpr uu) (middle_corner (Or.inl rfl) hv X Y U C H)
    have t := mul_nonneg (sub_nonneg.mpr lu) (middle_corner (Or.inr rfl) hv X Y U C H)
    norm_num [slow] at l t ⊢
    linarith only [l,t]
  have l := mul_nonneg (sub_nonneg.mpr uv) (row 0 (Or.inl rfl))
  have t := mul_nonneg lv (row 300 (Or.inr rfl))
  norm_num [slow] at l t ⊢
  linarith only [l,t]
set_option maxHeartbeats 1600000 in
theorem corners_corner {u v : ℝ} (hu : u = 300 ∨ u = 700) (hv : v = 0 ∨ v = 15)
    (X Y U C H : ℝ) : 0 ≤ fast u v X Y U C H := by
  unfold fast
  apply eliminate
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> norm_num [Test]

theorem corners {u v : ℝ} (lu : 300 ≤ u) (uu : u ≤ 700) (lv : 0 ≤ v) (uv : v ≤ 15)
    (X Y U C H : ℝ) : 0 ≤ fast u v X Y U C H := by
  have row (v : ℝ) (hv : v = 0 ∨ v = 15) : 0 ≤ fast u v X Y U C H := by
    have l := mul_nonneg (sub_nonneg.mpr uu) (corners_corner (Or.inl rfl) hv X Y U C H)
    have t := mul_nonneg (sub_nonneg.mpr lu) (corners_corner (Or.inr rfl) hv X Y U C H)
    norm_num [fast] at l t ⊢
    linarith only [l,t]
  have l := mul_nonneg (sub_nonneg.mpr uv) (row 0 (Or.inl rfl))
  have t := mul_nonneg lv (row 15 (Or.inr rfl))
  norm_num [fast] at l t ⊢
  linarith only [l,t]

end Both
#print axioms Both.corners
end
end GlobalEnvZ.Crossing.Net
