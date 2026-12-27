import NetSlowCoreCorrect
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace SlowCore

open Critical AllCapture
open Critical.Cut
variable {b g d f w q t H C D Q T h lo hi : ℝ}
variable {B V β : ℝ}

def distance (x p : Species) := |Cut.total x-Cut.total p|+|x 5-p 5|

structure Scale (k : Nine.Rates) (m A C H : ℝ) (x : Species) : Prop where
  mass : k 8*mobile x ≤ A*k 7
  output : k 8*Cut.total x ≤ H
  pool : k 8*x 5 ≤ C
  growth : m ≤ C*k 7

theorem product_change {x y a b k X Y U V : ℝ}
    (pk : 0 ≤ k) (ux : k*|x| ≤ X) (uy : k*|b| ≤ Y)
    (a1 : |a-b| ≤ U) (x1 : |x-y| ≤ V) :
    |k*(x*a-y*b)| ≤ X*U+Y*V := by
  rw [show x*a-y*b=x*(a-b)+b*(x-y) by ring,abs_mul,abs_of_nonneg pk]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) pk).trans
  rw [mul_add,abs_mul,abs_mul,← mul_assoc,← mul_assoc]
  exact add_le_add (mul_le_mul ux a1 (abs_nonneg _) ((mul_nonneg pk (abs_nonneg _)).trans ux))
    (mul_le_mul uy x1 (abs_nonneg _) ((mul_nonneg pk (abs_nonneg _)).trans uy))

theorem lag_change (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (x y : Species) :
    |lag b g d x-lag b g d y| ≤ (b+g+d)*size (x-y) := by
  have eq : lag b g d x-lag b g d y = lag b g d (x-y) := by
    simp [lag,read]; ring
  rw [eq]
  generalize x-y = z
  unfold lag read size
  rw [add_zero]
  apply (abs_add_le _ _).trans
  apply le_trans (add_le_add (abs_add_le _ _) le_rfl)
  apply le_trans (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl)
  simp only [abs_mul,abs_of_pos pb,abs_of_pos (add_pos pb pg),abs_of_pos (add_pos (add_pos pb pg) pd)]
  linarith only [mul_nonneg pd.le (abs_nonneg (z 1)),mul_nonneg (add_pos pg pd).le (abs_nonneg (z 2))]

theorem lag_size (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (hn : ∀ i, 0 ≤ x i) :
    |lag b g d x| ≤ (b+g+d)*mobile x := by
  simpa [size,mobile,lag,read,abs_of_nonneg (hn _)] using lag_change pb pg pd x 0

theorem paired (x y : Species) :
    |x 0-y 0| ≤ size (x-y) ∧ |x 7-y 7| ≤ size (x-y) := by
  simp only [size,Pi.sub_apply]
  constructor <;> linarith only [abs_nonneg (x 0-y 0),abs_nonneg (x 1-y 1),
    abs_nonneg (x 2-y 2),abs_nonneg (x 7-y 7)]

#print axioms product_change
#print axioms lag_change
end SlowCore
end
end GlobalEnvZ.Crossing.Net
