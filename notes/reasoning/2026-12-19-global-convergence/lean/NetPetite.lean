import NetNormal
import NetAllowance
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Wide
open MeasureTheory Both
variable {n : ℝ}

def light (w j t X Y U H : ℝ) :=
  (121/10*w+j-t)*H^2+1469*X^2+395*U^2+395*Y^2-
    (1079/100*w+j-140)*X*H-21/100*w*Y*H-794*X*Y-500*U*Y

theorem small_end {w j t : ℝ} (h : (w = 0 ∧ j = 10 ∧ t = 0) ∨
    (w = 200 ∧ j = 10 ∧ t = 0) ∨ (w = 200 ∧ j = 0 ∧ t = 100) ∨
    (w = 200 ∧ j = 10 ∧ t = 100)) (X Y U H : ℝ) : 0 ≤ light w j t X Y U H := by
  have f : Both.Test (121/10*w+j-t) 1469 1 395 395 (1079/100*w+j-140)
      (21/100*w) 794 0 0 500 := by
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> norm_num [Both.Test]
  simpa [light] using Both.eliminate f X Y U 0 H

theorem petite {u : ℝ} (pu : 0 < u) :
    ∃ w t : ℝ, 0 ≤ w ∧ Safe (w*u) t ∧ ∀ X Y U H, 0 ≤ light w (w*u) t X Y U H := by
  rcases le_total (10/u) 200 with l|l
  · have e := div_mul_cancel₀ (10:ℝ) pu.ne'
    refine ⟨10/u,0,by positivity,Or.inl ⟨e,rfl⟩,?_⟩
    intro X Y U H
    rw [e]
    have a := mul_nonneg (sub_nonneg.mpr l)
      (small_end (Or.inl ⟨rfl,rfl,rfl⟩) X Y U H)
    have b := mul_nonneg (show 0 ≤ 10/u by positivity)
      (small_end (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)) X Y U H)
    unfold light at a b ⊢
    linarith only [a,b]
  have u' := (le_div_iff₀ pu).mp l
  refine ⟨200,100,by norm_num,Or.inr ⟨by positivity,by linarith,rfl⟩,?_⟩
  intro X Y U H
  have a := mul_nonneg (sub_nonneg.mpr u')
    (small_end (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))) X Y U H)
  have b := mul_nonneg (show 0 ≤ 200*u by positivity)
    (small_end (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩))) X Y U H)
  unfold light at a b ⊢
  linarith only [a,b]

end Wide
#print axioms Wide.petite
end
end GlobalEnvZ.Crossing.Net
