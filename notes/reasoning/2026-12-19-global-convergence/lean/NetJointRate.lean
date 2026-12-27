import NetDoseGlobal
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace JointRate
open Coupled Coupled.Wide Profile Cube Dose

/-- A symmetric multiplicative bound on two positive measurements. -/
structure Within (c x y : ℝ) : Prop where
  left : 0 < x
  right : 0 < y
  forward : x ≤ c*y
  back : y ≤ c*x

namespace Within
variable {c d x y z u v : ℝ}

theorem symm (h : Within c x y) : Within c y x := ⟨h.right,h.left,h.back,h.forward⟩

theorem pos (h : Within c x y) : 0 < c :=
  pos_of_mul_pos_left (h.left.trans_le h.forward) h.right.le

theorem refl (h : 0 < x) : Within 1 x x := ⟨h,h,by simp,by simp⟩

theorem mono (h : Within c x y) (le : c ≤ d) : Within d x y :=
  ⟨h.left,h.right,h.forward.trans (mul_le_mul_of_nonneg_right le h.right.le),
    h.back.trans (mul_le_mul_of_nonneg_right le h.left.le)⟩

theorem widen {a : ℝ} {i j : ℕ} (h : Within (a^i) x y) (ha : 1 ≤ a) (ij : i ≤ j) :
    Within (a^j) x y := h.mono (pow_le_pow_right₀ ha ij)

theorem add (h : Within c x y) (g : Within c u v) : Within c (x+u) (y+v) :=
  ⟨add_pos h.left g.left,add_pos h.right g.right,
    by rw [mul_add]; exact add_le_add h.forward g.forward,
    by rw [mul_add]; exact add_le_add h.back g.back⟩

theorem trans (h : Within c x y) (g : Within d y z) : Within (c*d) x z := by
  refine ⟨h.left,g.right,?_,?_⟩
  · rw [mul_assoc]
    exact h.forward.trans (mul_le_mul_of_nonneg_left g.forward h.pos.le)
  rw [mul_comm c,mul_assoc]
  exact g.back.trans (mul_le_mul_of_nonneg_left h.back g.pos.le)

theorem mul (h : Within c x y) (g : Within d u v) : Within (c*d) (x*u) (y*v) := by
  refine ⟨mul_pos h.left g.left,mul_pos h.right g.right,?_,?_⟩
  · rw [mul_mul_mul_comm]
    exact mul_le_mul h.forward g.forward g.left.le (mul_pos h.pos h.right).le
  rw [mul_mul_mul_comm]
  exact mul_le_mul h.back g.back g.right.le (mul_pos h.pos h.left).le

theorem inv (h : Within c x y) : Within c x⁻¹ y⁻¹ := by
  have hx := h.left
  have hy := h.right
  refine ⟨by positivity,by positivity,?_,?_⟩
  · field_simp; rw [mul_comm _ c]; exact h.back
  field_simp; rw [mul_comm _ c]; exact h.forward

theorem div (h : Within c x y) (g : Within d u v) : Within (c*d) (x/u) (y/v) := by
  simpa only [div_eq_mul_inv] using h.mul g.inv

theorem rel {e : ℝ} (h : Within (1+e) x y) (he : 0 ≤ e) : |x-y| ≤ y*e := by
  have a := h.forward
  have b := h.back
  apply abs_le.mpr
  constructor
  · rcases le_total x y with f|f
    · linarith only [b,mul_le_mul_of_nonneg_right f he]
    linarith only [f,mul_nonneg h.right.le he]
  linarith only [a]
end Within
#print axioms Within.rel
end JointRate
end
end GlobalEnvZ.Crossing.Net
