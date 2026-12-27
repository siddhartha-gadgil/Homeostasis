import VariationRelease
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory

namespace Binding
namespace Removal

def sign (x : ℝ) := if x < 0 then (-1:ℝ) else 1

theorem signed (x : ℝ) : sign x * x = |x| := by
  unfold sign
  split
  · simp [abs_of_neg (by assumption : x < 0)]
  · simp [abs_of_nonneg (by linarith : 0 ≤ x)]

theorem upper (x y : ℝ) : sign x * y ≤ |y| := by
  unfold sign
  split
  · simpa using neg_le_abs y
  · simpa using le_abs_self y

theorem half (hk : ∀ i, 0 < k i) {u : Bundle} (rm : u.2 (H-A) = 0)
    (link : action k m E R u (H-A) = 0) {c : ℝ} (hc : c ≤ 1) :
    2 * |u.2 p| ≤ total c u.2 := by
  rw [(basic rm).2.2.2.2.1,sub_eq_zero] at link
  have eq : u.2 p + u.2 l + u.2 r + u.2 g + u.2 (s c) = (c-1)*u.2 U := by
    simp [p,l,r,g,s]; ring
  have pos : 0 ≤ sign (u.2 p)*u.2 U := by
    apply nonneg_of_mul_nonneg_right _ (hk 10)
    rw [mul_left_comm,link,mul_left_comm,signed]
    exact mul_nonneg (hk _).le (abs_nonneg _)
  have a (v) : -(sign (u.2 p)*u.2 v) ≤ |u.2 v| := by
    simpa using upper (u.2 p) (-u.2 v)
  have b := congrArg (fun y => sign (u.2 p)*y) eq
  simp only [mul_add,signed] at b
  unfold total
  linarith [a l,a r,a g,a (s c),mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) pos]

def face (c : ℝ) (z : Covector Species) : Species :=
  sign (z p) • p + sign (z l) • l + sign (z r) • r + sign (z g) • g + sign (z (s c)) • s c

theorem below (c : ℝ) (z w : Covector Species) : w (face c z) ≤ total c w := by
  simp only [face,total,map_add,map_smul,smul_eq_mul]
  exact add_le_add (add_le_add (add_le_add (add_le_add (upper _ _) (upper _ _))
    (upper _ _)) (upper _ _)) (upper _ _)

theorem touch (c : ℝ) (z : Covector Species) : z (face c z) = total c z := by
  simp [face,total,signed]

#print axioms half

end Removal
end Binding
end
end GlobalEnvZ.Variation
