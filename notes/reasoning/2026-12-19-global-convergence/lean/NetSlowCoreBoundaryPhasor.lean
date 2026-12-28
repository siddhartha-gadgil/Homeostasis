import NetSlowCoreBoundarySector
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Phasor
variable {s u v : ℂ} {A B C D F J O : ℝ}
variable {k : Nine.Rates} {a z t p r c y h : ℂ}

structure Balance (k : Nine.Rates) (s a z t p r c y h : ℂ) : Prop where
  first : k 1*z = (s+k 0)*a + s*h
  second : (s+k 1+k 2)*z = k 0*a+k 3*t+k 7*c
  third : (s+((k 3+k 4 : ℝ) : ℂ))*t = k 2*z
  donor : k 4*t = s*p+(s+k 7)*c
  accept : k 10*h = s*r+(s+k 7)*c
  total : r+c+y+h = 0

def branch (k : Nine.Rates) (s : ℂ) :=
  k 2*((s+k 4)/(s+((k 3+k 4 : ℝ) : ℂ)))
def G (k : Nine.Rates) (s : ℂ) := s+branch k s

theorem branch_eq (hk : ∀ i, 0 < k i) (rs : 0 ≤ s.re)
    (b : Balance k s a z t p r c y h) :
    branch k s*z = (s+k 4)*t := by
  unfold branch
  apply mul_left_cancel₀ (right rs (add_pos (hk 3) (hk 4)))
  have e := right rs (add_pos (hk 3) (hk 4))
  rw [mul_left_comm _ (s+↑(k 4)),b.third]
  field_simp

theorem passive (hk : ∀ i, 0 < k i) (rs : 0 ≤ s.re) :
    sector s (branch k s) ∧ sector s (G k s) := by
  have j : sector s (branch k s) :=
    (ratio rs (add_pos (hk 3) (hk 4)) (hk 4).le (le_add_of_nonneg_left (hk 3).le)).scale (hk 2)
  exact ⟨j,sector.add ⟨rs,mul_self_nonneg _⟩ j⟩

theorem reduced (hk : ∀ i, 0 < k i) (rs : 0 ≤ s.re)
    (b : Balance k s a z t p r c y h) :
    (k 1+G k s)*z = k 0*a+k 7*c := by
  have u := b.third
  rw [Complex.ofReal_add] at u
  unfold G
  rw [add_mul,add_mul,branch_eq hk rs b]
  linear_combination b.second + u

theorem strict (rs : 0 ≤ s.re) (i : s.im ≠ 0) (ha : 0 < A) :
    ‖(A:ℂ)‖ < ‖s+A‖ := by
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im]
  linarith only [sq_nonneg s.re,mul_nonneg rs ha.le,sq_pos_of_ne_zero i]

end Phasor
#print axioms Phasor.reduced
#print axioms Phasor.strict
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
