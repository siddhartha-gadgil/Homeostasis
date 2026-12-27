import NetBounds
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


structure Prices (k : Nine.Rates) (p : Species) where
  c : ℝ
  h : ℝ
  cp : 0 < c
  hp : 0 < h
  bind : c*k 5*p 3 = k 7
  remove : h*k 8*p 0 = k 10

def Prices.first (a : Prices k p) (m : ℝ) := k 7+a.c*(k 6+k 7+m)
def Prices.last (a : Prices k p) (m : ℝ) := k 10+a.h*(k 9+k 10+m)

theorem transfer_row (hm : 0 < m) (hp : Growth.PositiveSteady k m E R p)
    (hx : x ∈ pool E R) :
    let z := x-p
    let v := velocity k m E R x
    v 5 = k 5*x 4*(-U z-z 5)-k 5*p 3*(V z+z 5)-(k 6+k 7+m)*z 5 := by
  intro z v
  have tx : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun hx.2 0
  have rx : x 4+x 5+x 6+x 7 = R := congrFun hx.2 1
  have ep := Critical.equilibrium_totals hm p hp.2
  have tp : p 0+p 1+p 2+p 3+p 5+p 7 = E := congrFun ep 0
  have rp : p 4+p 5+p 6+p 7 = R := congrFun ep 1
  have pp : -U z-z 5 = x 3-p 3 := by simp [U,Y,X,z]; linarith
  have rr : -(V z+z 5) = x 4-p 4 := by simp [V,z]; linarith
  rw [pp,sub_eq_add_neg (_ * _ * _) (_ * _ * _),← mul_neg,rr]
  have q := hp.2 5
  change velocity k m E R p 5 = 0 at q
  simp [velocity,envz_field,v,z] at q ⊢
  linarith only [q]

theorem chemical (hm : 0 < m) (hp : Growth.PositiveSteady k m E R p)
    (a : Prices k p) (hx : x ∈ pool E R) :
    let z := x-p
    let v := velocity k m E R x
    V z*V v+a.c*(z 5*v 5)+a.h*(z 7*v 7) +
      (m*(V z*V z)+a.first m*(z 5*z 5)+a.last m*(z 7*z 7)) =
    a.c*k 5*(x 4*z 5*(-U z-z 5))+a.h*k 8*(x 6*z 7*(X z-z 7)) := by
  intro z v
  have e : velocity k m E R p = 0 := funext hp.2
  have ee : V (velocity k m E R p) = 0 := by rw [e]; simp [V]
  have vp : V v = k 7*z 5-k 10*z 7-m*V z := by
    rw [pooled] at ee
    unfold v
    rw [pooled]
    simp [V,net,z] at ee ⊢
    linarith only [ee]
  have vc : v 5 = k 5*x 4*(-U z-z 5)-k 5*p 3*(V z+z 5)-(k 6+k 7+m)*z 5 :=
    transfer_row hm hp hx
  have vh : v 7 = k 8*x 6*(X z-z 7)+k 8*p 0*(V z-z 7)-(k 9+k 10+m)*z 7 := by
    have q := congrFun e 7
    simp [velocity,envz_field,v,z,X,V] at q ⊢
    linarith only [q]
  rw [vp,vc,vh]
  unfold Prices.first Prices.last
  linear_combination -(z 5*(V z+z 5))*a.bind + (z 7*(V z-z 7))*a.remove

#print axioms chemical
end
end GlobalEnvZ.Crossing.Net
