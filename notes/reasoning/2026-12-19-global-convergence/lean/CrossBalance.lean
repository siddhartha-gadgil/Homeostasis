import CrossContact
namespace GlobalEnvZ.Crossing
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


structure Weights (k : Nine.Rates) (m : ℝ) (p : Species) where
  r : ℝ
  u : ℝ
  v : ℝ
  l : ℝ
  up : 0 < u
  lp : 0 < l
  z : r*k 1 - u*(k 1+k 2+m) + v*k 2 = 0
  t : u*k 3 - v*(k 3+k 4+m) = 0
  a : r*(k 0+m) - u*k 0 = l*(k 8*p 6)

theorem weights (hk : ∀ i, 0 < k i) (hm : 0 < m) (hp : Growth.PositiveSteady k m E R p) :
    Nonempty (Weights k m p) := by
  let u := k 1*(k 3+k 4+m)
  let r := u + m*(k 3+k 4+m) + k 2*(k 4+m)
  have up := mul_pos (hk 1) (add_pos (add_pos (hk 3) (hk 4)) hm)
  have ru : u < r := by
    unfold r
    exact lt_trans (lt_add_of_pos_right _ (mul_pos hm (add_pos (add_pos (hk 3) (hk 4)) hm)))
      (lt_add_of_pos_right _ (mul_pos (hk 2) (add_pos (hk 4) hm)))
  have ap : 0 < r*(k 0+m)-u*k 0 := sub_pos.mpr
    (mul_lt_mul_of_pos_of_nonneg' ru (lt_add_of_pos_right _ hm).le (hk 0) (up.trans ru).le)
  have b := mul_pos (hk 8) (hp.1 6)
  refine ⟨r,u,k 1*k 3,_,up,div_pos ap b,?_,?_,(div_mul_cancel₀ _ b.ne').symm⟩
  · unfold r u; ring
  · unfold u; ring

namespace Weights
variable (b : Weights k m p)
def L (x : Species) := b.r*(x 0+x 7)+b.u*x 1+b.v*x 2-b.u*V x+b.l*x 7
def K := b.r*m+b.l*(k 9+k 10+m)-b.u*k 10

theorem balance (x : Species) : b.L (velocity k m E R x) =
    b.u*m*(E+V x)-b.K*x 7+b.l*k 8*x 0*(x 6-p 6) := by
  simp [L,K,V,velocity,envz_field]
  linear_combination x 1*b.z + x 2*b.t - x 0*b.a

theorem test : Test b.L := by
  refine ⟨by unfold L V; fun_prop,?_⟩
  intro z v d
  have a := hasDerivAt_pi.mp d
  exact ((((((a 0).add (a 7)).const_mul b.r).add ((a 1).const_mul b.u)).add
    ((a 2).const_mul b.v)).sub ((vtest.2 z v d).const_mul b.u)).add ((a 7).const_mul b.l)

#print axioms balance
end Weights
end
end GlobalEnvZ.Crossing
