import NetResidual
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Wide
open MeasureTheory
variable {n : ℝ}
variable {z v : Species}

def unitCost (k : Nine.Rates) (R : ℝ) := 1/(exitRate k+k 5*R)

theorem capture (band : Region k n) (row : System k n x p z v) (pd : 0 ≤ k 5*p 3)
    {c : ℝ} (nc : 0 ≤ c) :
    c*(z 5*v 5) ≤ -(c*(k 5*x 4))*z 5*(U z+z 5)-
      c*(k 5*p 3)*V z*z 5-(c*exitRate k)*(z 5)^2 := by
  rw [row.complex,exitRate,band.j]
  linarith only [mul_nonneg (mul_nonneg nc pd) (sq_nonneg (z 5))]

theorem drive (band : Region k n) (hr : 0 < R) (hx : x ∈ pool E R) (rx : 5/8*R ≤ x 4)
    (pd : 0 ≤ k 5*p 3) (ud : n*(k 5*p 3) ≤ 3/5*exitRate k) :
    let c := unitCost k R
    let u := c*exitRate k
    let r := c*(k 5*x 4)
    0 < c ∧ 0 ≤ u ∧ u+r ≤ 1 ∧ 5/8*(1-u) ≤ r ∧ 0 ≤ c*(k 5*p 3)*n ∧ c*(k 5*p 3)*n ≤ 3/5 := by
  intro c u r
  have pe : 0 < exitRate k := by unfold exitRate; have := band.pos 6; have := band.pos 7; positivity
  have pn : 0 < n := by linarith [band.big]
  have pb := band.pos 5
  have pc : 0 < c := one_div_pos.mpr (by positivity)
  have e : c*(exitRate k+k 5*R) = 1 := one_div_mul_cancel (by positivity)
  have reg : x 4+x 5+x 6+x 7 = R := congrFun hx.2 1
  have nn : ∀ i, 0 ≤ x i := hx.1
  have hi : x 4 ≤ R := by linarith only [reg,nn 5,nn 6,nn 7]
  unfold u r
  refine ⟨pc,(mul_pos pc pe).le,?_,?_,by positivity,?_⟩
  · linarith only [e,mul_le_mul_of_nonneg_left hi (mul_pos pc pb).le]
  · linarith only [e,mul_le_mul_of_nonneg_left rx (mul_pos pc pb).le]
  linarith only [e,mul_le_mul_of_nonneg_left ud pc.le,mul_pos pc (mul_pos pb hr)]

end Wide
#print axioms Wide.drive
end
end GlobalEnvZ.Crossing.Net
