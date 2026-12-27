import AreaVisits
namespace GlobalEnvZ.Flat
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R y : ℝ} {k : Nine.Rates} {S : Set Species} {p : Species}

def Z (x : Species) := x 0+x 1
def W (x : Species) := Z x+x 2

structure Box (k : Nine.Rates) (m E y s : ℝ) where
  a : ℝ
  h : ℝ
  z : ℝ
  w : ℝ
  adp : (k 0+k 1+k 8*y+m)*a ≤ k 1*z+(k 9+k 10)*h
  rem : (k 9+k 10+m)*h ≤ k 8*y*a
  free : (k 2+k 3+m)*z ≤ k 2*a+k 3*w+k 10*h+s*m*(E+y)
  stock : (k 4+m)*w ≤ k 4*z+k 10*h+s*m*(E+y)

def rho (k : Nine.Rates) (m y : ℝ) := k 8*y/(k 9+k 10+m)
def alpha (k : Nine.Rates) (m y : ℝ) := k 1/(k 0+k 1+m+m*rho k m y)
def coeff (k : Nine.Rates) (m y : ℝ) :=
  ((k 4+m)*(k 2+k 3+m)-k 3*k 4) -
  ((k 4+m)*k 2+(k 4+m+k 3)*k 10*rho k m y)*alpha k m y

variable {s : ℝ}
theorem Box.control (b : Box k m E y s) (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : 0 ≤ y) :
    b.h ≤ rho k m y*b.a ∧ b.a ≤ alpha k m y*b.z ∧
    coeff k m y*b.z ≤ (k 4+m+k 3)*(s*m*(E+y)) := by
  have d := add_pos (add_pos (hk 9) (hk 10)) hm
  have r : 0 ≤ rho k m y := div_nonneg (mul_nonneg (hk 8).le hy) d.le
  have h : b.h ≤ rho k m y*b.a := by
    unfold rho
    rw [div_mul_eq_mul_div,le_div_iff₀ d,mul_comm b.h]
    exact b.rem
  have f := div_mul_cancel₀ (k 8*y) d.ne'
  change rho k m y*(k 9+k 10+m) = _ at f
  have a : b.a ≤ alpha k m y*b.z := by
    unfold alpha
    rw [div_mul_eq_mul_div,le_div_iff₀ (add_pos_of_pos_of_nonneg
      (add_pos (add_pos (hk 0) (hk 1)) hm) (mul_nonneg hm.le r))]
    linarith only [b.adp,mul_le_mul_of_nonneg_left h (add_pos (hk 9) (hk 10)).le,
      congrArg (fun v => v*b.a) f]
  refine ⟨h,a,?_⟩
  have u := add_pos (hk 4) hm
  have v := add_pos u (hk 3)
  have l := add_nonneg (mul_pos u (hk 2)).le (mul_nonneg (mul_pos v (hk 10)).le r)
  unfold coeff
  linarith only [mul_le_mul_of_nonneg_left b.free u.le,
    mul_le_mul_of_nonneg_left b.stock (hk 3).le,
    mul_le_mul_of_nonneg_left h (mul_pos v (hk 10)).le,mul_le_mul_of_nonneg_left a l]

end
end GlobalEnvZ.Flat
