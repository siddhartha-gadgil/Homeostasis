import NetSlowCoreBoundaryChange
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Mixed
variable {α y : ℝ}

def read (α : ℝ) (x : Species) := x 6 + α*x 7
def X (α : ℝ) (x : Species) := x 0 + α*x 7
def Z (α : ℝ) (x : Species) := X α x + x 1
def W (α : ℝ) (x : Species) := Z α x + x 2

structure Bound (k : Nine.Rates) (m E α y s : ℝ) where
  a : ℝ
  z : ℝ
  w : ℝ
  h : ℝ
  first : (k 0+k 1+m)*a ≤ k 1*z + (α*k 0-(1-α)*m)*h
  second : (k 2+k 3+m)*z ≤ k 2*a + k 3*w + k 10*h + s*m*(E+y)
  third : (k 4+m)*w ≤ k 4*z + k 10*h + s*m*(E+y)

theorem order (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E) (hy : 0 ≤ y)
    (b : Bound k m E α y 1) (c : Bound k m E α y (-1))
    (pb : 0 ≤ b.h) (pc : 0 ≤ -c.h) (gap : 0 < b.h+c.h) :
    b.a*(-c.h)+c.a*b.h ≤ 0 := by
  by_contra! ha
  let a := b.a*(-c.h)+c.a*b.h
  let z := b.z*(-c.h)+c.z*b.h
  let w := b.w*(-c.h)+c.w*b.h
  have pa : 0 < a := ha
  have az : a < z := by
    apply lt_of_mul_lt_mul_left _ (hk 1).le
    have l : (k 0+k 1+m)*a ≤ k 1*z := by
      unfold a z
      linarith only [mul_le_mul_of_nonneg_right b.first pc,mul_le_mul_of_nonneg_right c.first pb]
    linarith only [l,mul_pos (add_pos_of_pos_of_nonneg (hk 0) hm) pa]
  have pz := pa.trans az
  have loss := mul_nonneg (mul_nonneg hm (add_nonneg he.le hy)) gap.le
  have wz : w ≤ z := by
    apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg (hk 4) hm)
    have l : (k 4+m)*w ≤ k 4*z := by
      unfold w z
      linarith only [mul_le_mul_of_nonneg_right b.third pc,mul_le_mul_of_nonneg_right c.third pb,loss]
    linarith only [l,mul_nonneg hm pz.le]
  have l : (k 2+k 3+m)*z ≤ k 2*a + k 3*w := by
    unfold a z w
    linarith only [mul_le_mul_of_nonneg_right b.second pc,mul_le_mul_of_nonneg_right c.second pb,loss]
  linarith only [l,mul_lt_mul_of_pos_left az (hk 2),mul_le_mul_of_nonneg_left wz (hk 3).le,
    mul_nonneg hm pz.le]

end Mixed
#print axioms Mixed.order
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
