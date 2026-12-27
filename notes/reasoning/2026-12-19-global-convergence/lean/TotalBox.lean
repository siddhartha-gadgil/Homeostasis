import FlatOutput
namespace GlobalEnvZ.Total
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R y : ℝ} {k : Nine.Rates} {S : Set Species} {p : Species}

def output (x : Species) := x 6+x 7
def X (x : Species) := x 0+x 7
def Z (x : Species) := X x+x 1
def W (x : Species) := Z x+x 2

structure Box (k : Nine.Rates) (m E y L s : ℝ) where
  a : ℝ
  h : ℝ
  z : ℝ
  w : ℝ
  adp : (k 0+k 1+m)*a ≤ k 1*z+k 0*h
  rem : (k 9+k 10+m+L)*h ≤ L*a
  free : (k 2+k 3+m)*z ≤ k 2*a+k 3*w+k 10*h+s*m*(E+y)
  stock : (k 4+m)*w ≤ k 4*z+k 10*h+s*m*(E+y)

def rho (k : Nine.Rates) (m L : ℝ) := L/(k 9+k 10+m+L)
def alpha (k : Nine.Rates) (m L : ℝ) := k 1/(k 0+k 1+m-k 0*rho k m L)
def coeff (k : Nine.Rates) (m L : ℝ) :=
  ((k 4+m)*(k 2+k 3+m)-k 3*k 4) -
  ((k 4+m)*k 2+(k 4+m+k 3)*k 10*rho k m L)*alpha k m L

variable {s L : ℝ}
theorem gains (hk : ∀ i, 0 < k i) (hm : 0 < m) (hl : 0 ≤ L) :
    0 ≤ rho k m L ∧ 0 < k 0+k 1+m-k 0*rho k m L ∧ 0 ≤ alpha k m L := by
  have d := add_pos_of_pos_of_nonneg (add_pos (add_pos (hk 9) (hk 10)) hm) hl
  have r : rho k m L < 1 := (div_lt_one d).mpr (by linarith [hk 9,hk 10])
  have a : 0 < k 0+k 1+m-k 0*rho k m L := by
    linarith [mul_lt_mul_of_pos_left r (hk 0),hk 1]
  exact ⟨div_nonneg hl d.le,a,div_nonneg (hk 1).le a.le⟩

theorem Box.control (b : Box k m E y L s) (hk : ∀ i, 0 < k i) (hm : 0 < m) (hl : 0 ≤ L) :
    b.h ≤ rho k m L*b.a ∧ b.a ≤ alpha k m L*b.z ∧
    coeff k m L*b.z ≤ (k 4+m+k 3)*(s*m*(E+y)) := by
  obtain ⟨r,d,_⟩ := gains hk hm hl
  have h : b.h ≤ rho k m L*b.a := by
    unfold rho
    rw [div_mul_eq_mul_div,le_div_iff₀
      (add_pos_of_pos_of_nonneg (add_pos (add_pos (hk 9) (hk 10)) hm) hl),mul_comm b.h]
    exact b.rem
  have a : b.a ≤ alpha k m L*b.z := by
    unfold alpha
    rw [div_mul_eq_mul_div,le_div_iff₀ d]
    linarith only [b.adp,mul_le_mul_of_nonneg_left h (hk 0).le]
  refine ⟨h,a,?_⟩
  have u := add_pos (hk 4) hm
  have v := add_pos u (hk 3)
  have l := add_nonneg (mul_pos u (hk 2)).le (mul_nonneg (mul_pos v (hk 10)).le r)
  unfold coeff
  linarith only [mul_le_mul_of_nonneg_left b.free u.le,
    mul_le_mul_of_nonneg_left b.stock (hk 3).le,
    mul_le_mul_of_nonneg_left h (mul_pos v (hk 10)).le,mul_le_mul_of_nonneg_left a l]

end
end GlobalEnvZ.Total
