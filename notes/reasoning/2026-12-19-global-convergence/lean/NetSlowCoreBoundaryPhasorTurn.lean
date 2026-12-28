import NetSlowCoreBoundaryPhasorLoss
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Phasor
variable {s u v : ℂ} {A B C D F J O : ℝ}
variable {k : Nine.Rates} {a z t p r c y h : ℂ}

theorem turn (rs : 0 ≤ s.re) (i : s.im ≠ 0) (pu : 0 < u.re) (hu : 0 ≤ s.im*u.im)
    (hj : 0 < J) (ha : 0 < A) : s*u*(s+J) ≠ (A:ℂ) := by
  intro e
  have q := (eq_div_iff (right rs hj)).mpr e
  have f : 0 < s.im*(s*u).im := by
    rw [Complex.mul_im]
    linarith only [mul_pos (sq_pos_of_ne_zero i) pu,mul_nonneg rs hu]
  rw [q,Complex.div_im,Complex.ofReal_im,Complex.ofReal_re,Complex.add_im,
    Complex.ofReal_im,add_zero,zero_mul,zero_div,zero_sub,mul_neg,← mul_div_assoc] at f
  apply (not_lt_of_ge _ : ¬ 0 < -(s.im * (A * s.im) / Complex.normSq (s + ↑J))) f
  rw [mul_left_comm]
  exact neg_nonpos.mpr (div_nonneg (mul_nonneg ha.le (mul_self_nonneg _)) (Complex.normSq_nonneg _))

theorem no_accept (hk : ∀ i, 0 < k i) (rs : 0 ≤ s.re) (i : s.im ≠ 0)
    (b : Balance k s a z t p r c y h) (ay : a*y = 0) (hr : r = 0) : c = 0 := by
  have e := b.accept
  rw [hr,mul_zero,zero_add] at e
  rcases mul_eq_zero.mp ay with ha|hy
  · by_contra n
    have f := b.first
    have g := reduced hk rs b
    rw [ha,mul_zero,zero_add] at f g
    have sec := (passive hk rs).2
    have pos : 0 < ((k 1:ℂ)+G k s).re := by
      rw [Complex.add_re,Complex.ofReal_re]
      exact add_pos_of_pos_of_nonneg (hk 1) sec.1
    have p : 0 ≤ s.im*((k 1:ℂ)+G k s).im := by simpa using sec.2
    apply turn rs i pos p (hk 7) (mul_pos (mul_pos (hk 10) (hk 1)) (hk 7))
    apply mul_right_cancel₀ n
    rw [Complex.ofReal_mul,Complex.ofReal_mul]
    linear_combination -s*(↑(k 1)+G k s)*e - ↑(k 10)*(↑(k 1)+G k s)*f +
      ↑(k 10)*↑(k 1)*g
  apply (mul_eq_zero.mp (show (s+↑(k 7+k 10))*c = 0 by
    rw [Complex.ofReal_add]
    linear_combination -e + ↑(k 10)*b.total - ↑(k 10)*hr - ↑(k 10)*hy)).resolve_left
    (right rs (add_pos (hk 7) (hk 10)))

end Phasor
#print axioms Phasor.no_accept
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
