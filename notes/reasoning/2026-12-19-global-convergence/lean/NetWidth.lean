import NetDrive
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Wide
open MeasureTheory
variable {n : ℝ}

theorem pair_bound {s h t : ℝ} (ph : 0 < h) (cost : s^2 ≤ 4*h*t) (X Y : ℝ) :
    s*X*Y ≤ h*X^2+t*Y^2 := by
  apply le_of_mul_le_mul_left _ ph
  linarith only [sq_nonneg (2*h*X-s*Y),mul_le_mul_of_nonneg_right cost (sq_nonneg Y)]

theorem lateral (band : Region k n) (X Y : ℝ) :
    k 1*X*(Y-X) ≤ 21/400*Y^2 := by
  linarith only [mul_nonneg (band.pos 1).le (sq_nonneg (Y-2*X)),
    mul_le_mul_of_nonneg_right band.b (sq_nonneg Y)]

theorem width (band : Region k n) (a : ℝ) (pa : 5 ≤ a) (X Y H : ℝ) :
    a*k 1*X*(Y-X)+((k 9+k 10-k 1)/25-a*k 0)*X*H+k 1/25*Y*H ≤
    a^2/90*X^2+(21/400*a+1/500)*Y^2+24/100*H^2 := by
  have na : 0 ≤ a := by linarith
  let s := (k 9+k 10-k 1)/25-a*k 0
  have l : -(a/10) ≤ s := by
    unfold s
    linarith only [mul_le_mul_of_nonneg_left band.a na,band.b,band.floor,band.pos 9]
  have u : s ≤ a/10 := by
    unfold s
    linarith only [band.rev,band.pos 1,pa,mul_nonneg na (band.pos 0).le]
  have a' : s^2 ≤ 4*(23/100)*(a^2/90) := by
    linarith only [sq_nonneg a,mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr l)]
  have b' : (k 1/25)^2 ≤ 4*(1/100)*(1/500) := by
    linarith only [pow_le_pow_left₀ (band.pos 1).le band.b 2]
  have c := pair_bound (by norm_num) a' H X
  unfold s at c
  linarith only [c,pair_bound (by norm_num) b' H Y,mul_le_mul_of_nonneg_left
    (lateral band X Y) na]

end Wide
#print axioms Wide.width
end
end GlobalEnvZ.Crossing.Net
