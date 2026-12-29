import NetSlowCoreBoundaryWindowLooseGlobal
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace Mobile
open Excess Loose
variable {q M : ℝ} {w : Six}

/-- Signed deviations and coefficients at a stationary tilted observable. -/
structure Frame (q M m δ A B C D V X G H Z : ℝ) : Prop where
  scale : 0 < q
  size : 0 < M
  growth : 0 ≤ m
  low : m ≤ q/5
  dp : 0 ≤ δ
  cap : δ ≤ 21/20
  ap : 0 ≤ A
  small : A ≤ q
  bp : 0 ≤ B
  strict : 0 < A+δ*B+m
  cp : 0 ≤ C
  out : C ≤ D/100
  loss : 20*q ≤ D
  donor : V ≤ 24*M
  pool : X ≤ 21*M
  complex : H ≤ 131*M
  bound : |Z| ≤ 35*M

variable {δ A B C D V X G H Z : ℝ}

def rate (δ A B C D V X G H Z m l : ℝ) :=
  -A*(G-V)-m*G+l*B*(X-G-H)+(l-δ)*(C*Z-D*H)

theorem bottom (f : Frame q M m δ A B C D V X G H Z)
    {L : ℝ} (floor : 3*M ≤ L) (donor : V+3*M ≤ L)
    (hit : δ*H ≤ -(δ*(2*M)))
    (eq : rate δ A B C D V X G H Z m 0 = 0) : G ≤ L := by
  by_contra! gt
  have neg : 0 < (A+m+δ*q)*(G-L) := by
    have pos : 0 < A+m+δ*q := by
      rcases f.dp.eq_or_lt with h|h
      · simpa [← h] using f.strict
      exact add_pos_of_nonneg_of_pos (add_nonneg f.ap f.growth) (mul_pos h f.scale)
    exact mul_pos pos (sub_pos.mpr gt)
  have drift : 0 ≤ A*(G-V)+m*G := add_nonneg
    (mul_nonneg f.ap (sub_nonneg.mpr (by linarith [f.size])))
    (mul_nonneg f.growth (by linarith [f.size]))
  unfold rate at eq
  have a := abs_le.mp (scaled f.cp f.out f.bound)
  have b := mul_le_mul_of_nonneg_left hit (show 0 ≤ D by linarith [f.loss,f.scale])
  have c := mul_le_mul_of_nonneg_left f.loss (mul_nonneg f.dp f.size.le)
  have d := mul_le_mul_of_nonneg_left a.1 f.dp
  have z : δ = 0 := by
    by_contra h
    have p := mul_pos (mul_pos (lt_of_le_of_ne f.dp (Ne.symm h)) f.scale) f.size
    linarith only [eq,drift,b,c,d,p]
  rw [z] at neg eq
  linarith only [eq,neg,mul_le_mul_of_nonneg_left donor f.ap,mul_nonneg f.ap f.size.le,
    mul_le_mul_of_nonneg_left floor f.growth,mul_nonneg f.growth f.size.le]
end Mobile

end Window
end Rim
#print axioms Rim.Window.Mobile.bottom
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
