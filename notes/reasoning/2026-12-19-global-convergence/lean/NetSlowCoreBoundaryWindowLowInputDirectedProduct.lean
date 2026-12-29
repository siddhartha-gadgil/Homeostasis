import NetSlowCoreBoundaryWindowLowInputDirected
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace LowInput
open Excess Loose Driven
variable {η M H δ a b g n : ℝ}

open AllCapture
variable {ε U c : ℝ}

theorem directed_product {a y A Y D : ℝ} (hy : 0 ≤ y)
    (pa : 0 < A) (dn : 0 ≤ D) (sm : 4*D ≤ A)
    (side : c = 1 ∨ c = -1) (lim : c*(a-A) ≤ D) (bound : |y-Y| ≤ M) :
    c*(a*y-A*Y) ≤ Y*D+2*A*M := by
  have mn := (abs_nonneg _).trans bound
  rcases side with rfl|rfl
  · have l : a ≤ A+D := by linarith only [lim]
    linarith only [mul_le_mul_of_nonneg_right l hy,
      mul_le_mul_of_nonneg_left (abs_le.mp bound).2 (add_pos_of_pos_of_nonneg pa dn).le,
      mul_le_mul_of_nonneg_right (show D ≤ A by linarith) mn]
  have l : A-D ≤ a := by linarith only [lim]
  linarith only [mul_le_mul_of_nonneg_right l hy,
    mul_le_mul_of_nonneg_left (abs_le.mp bound).1 (sub_nonneg.mpr (show D ≤ A by linarith)),
    mul_nonneg pa.le mn,mul_nonneg dn mn]
theorem adverse_product {a y A Y D : ℝ} (hy : 0 ≤ y) (pa : 0 < A) (mn : 0 ≤ M) (dn : 0 ≤ D)
    (side : c = 1 ∨ c = -1) (lim : c*(a-A) ≤ D) (small : c = -1 → 2*D ≤ A)
    (hit : c*(y-Y) = -M) :
    c*(a*y-A*Y) ≤ Y*D-A*M/2 := by
  rcases side with rfl|rfl
  · have l : a ≤ A+D := by linarith only [lim]
    linarith only [mul_le_mul_of_nonneg_right l hy,congrArg (fun x => (A+D)*x) hit,
      mul_nonneg pa.le mn,mul_nonneg dn mn]
  have l : A-D ≤ a := by linarith only [lim]
  linarith only [mul_le_mul_of_nonneg_right l hy,congrArg (fun x => (A-D)*x) hit,
    mul_le_mul_of_nonneg_right (small rfl) mn]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.directed_product
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
