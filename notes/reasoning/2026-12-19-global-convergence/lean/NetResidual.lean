import NetRaw
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Wide
open MeasureTheory
variable {n : ℝ}
variable {z v : Species}

def delay (k : Nine.Rates) (n : ℝ) := k 3/k 2*(n/k 4)

theorem fraction (band : Region k n) :
    0 ≤ n/k 2 ∧ 0 ≤ delay k n ∧ n/k 2+delay k n ≤ 7/6 ∧ n/k 4 ∈ Icc (0:ℝ) 10 := by
  have pn : 0 < n := by linarith [band.big]
  have pc := band.pos 2
  have pf := band.pos 4
  have pd := band.pos 3
  unfold delay
  refine ⟨by positivity,by positivity,?_,by positivity,(div_le_iff₀ pf).mpr band.speed⟩
  field_simp
  linarith only [band.effective]

theorem residual (band : Region k n) (row : System k n x p z v)
    (b g e : ℝ) (pb : 0 ≤ b) (pg : 0 ≤ g+b*(k 3/k 2)) (de : e*(n/k 4) ≤ b) :
    b*(1/k 2)*Y z*Y v+(g+b*(k 3/k 2))*(1/k 4)*U z*U v ≤
      b*Y z*(X z-Y z+(n/k 2)*z 5)+g*U z*(Y z-U z+(n/k 4)*z 5)+
      b*delay k n*U z*z 5-e*delay k n*(Y z-U z)^2 := by
  have pc := band.pos 2
  have pf := band.pos 4
  have pd := band.pos 3
  have dl : e*delay k n ≤ b*(k 3/k 2) := by
    unfold delay
    linarith only [mul_le_mul_of_nonneg_right de (div_pos pd pc).le]
  have h : ∀ y u X C : ℝ,
      b*(1/k 2)*y*(k 2*(X-y)+k 3*(u-y)+n*C-y)+
      (g+b*(k 3/k 2))*(1/k 4)*u*(k 4*(y-u)+n*C-u) =
      b*y*(X-y+(n/k 2)*C)+g*u*(y-u+(n/k 4)*C)+b*delay k n*u*C-
      b*(k 3/k 2)*(y-u)^2-b*(1/k 2)*y^2-(g+b*(k 3/k 2))*(1/k 4)*u^2 := by
    intros
    unfold delay
    field_simp
    ring
  rw [row.atp,row.total,h]
  linarith only [mul_le_mul_of_nonneg_right dl (sq_nonneg (Y z-U z)),
    mul_nonneg (show 0 ≤ b*(1/k 2) by positivity) (sq_nonneg (Y z)),
    mul_nonneg (mul_nonneg pg (one_div_pos.mpr pf).le) (sq_nonneg (U z))]

end Wide
#print axioms Wide.residual
end
end GlobalEnvZ.Crossing.Net
