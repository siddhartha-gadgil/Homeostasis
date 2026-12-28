import NetSlowCoreBoundaryExtreme
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Phasor
variable {s u v : ℂ} {A B C D F J O : ℝ}

def sector (s u : ℂ) := 0 ≤ u.re ∧ 0 ≤ s.im*u.im

theorem sector.add (a : sector s u) (b : sector s v) : sector s (u+v) := by
  simp only [sector,Complex.add_re,Complex.add_im,mul_add]
  exact ⟨add_nonneg a.1 b.1,add_nonneg a.2 b.2⟩

theorem sector.scale (a : sector s u) (h : 0 < A) : sector s (A*u) := by
  simp [sector]
  exact ⟨mul_nonneg h.le a.1,by rw [mul_left_comm]; exact mul_nonneg h.le a.2⟩

theorem sector.bound (i : s.im ≠ 0) (a : sector s u) (b : sector s v) : ‖v‖ ≤ ‖u+v‖ := by
  have h : 0 ≤ u.im*v.im := by
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero i)
    linarith only [mul_nonneg a.2 b.2]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im]
  linarith only [h,mul_nonneg a.1 b.1,sq_nonneg u.re,sq_nonneg u.im]

theorem right (r : 0 ≤ s.re) (h : 0 < A) : s+A ≠ 0 := by
  intro e
  have t := congrArg Complex.re e
  simp at t
  linarith

theorem ratio (r : 0 ≤ s.re) (h : 0 < A) (j : 0 ≤ B) (l : B ≤ A) :
    sector s ((s+B)/(s+A)) := by
  simp only [sector,Complex.div_re,Complex.div_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,add_zero]
  constructor
  · rw [← add_div]
    exact div_nonneg (add_nonneg (mul_nonneg (add_nonneg r j) (add_nonneg r h.le))
      (mul_self_nonneg _)) (Complex.normSq_nonneg _)
  rw [← sub_div,← mul_div_assoc]
  apply div_nonneg _ (Complex.normSq_nonneg _)
  linarith only [mul_nonneg (sub_nonneg.mpr l) (sq_nonneg s.im)]

theorem feedback (r : 0 ≤ s.re) (ha : 0 < A) (ho : 0 < O) :
    ‖s*(s+O)+A*O‖ ≤ ‖(s+A)*(s+O)‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  have q : 0 ≤ 2*A*(s.re^2+s.im^2)*(s.re+O)+A^2*(s.re^2+s.im^2+2*O*s.re) := by positivity
  linarith only [q]

end Phasor
#print axioms Phasor.feedback
#print axioms Phasor.ratio
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
