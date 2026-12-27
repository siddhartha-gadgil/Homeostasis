import FlatRun
namespace GlobalEnvZ.Crossing
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


def V (x : Species) := x 6+x 7
def D (x : Species) := V x+x 5
def T (x : Species) := x 3+D x
def Z (q : ℝ) (x : Species) := T x+q*x 2
def W (q a : ℝ) (x : Species) := Z q x-a*(x 0+x 7)

structure Params (k : Nine.Rates) where
  q : ℝ
  a : ℝ
  qp : 0 < q
  ap : 0 < a
  qt : q*(k 3+k 4) = k 4
  atest : a*k 1 = q*k 2

theorem params (hk : ∀ i, 0 < k i) : Nonempty (Params k) := by
  let q := k 4/(k 3+k 4)
  have qp : 0 < q := div_pos (hk _) (add_pos (hk _) (hk _))
  exact ⟨q,q*k 2/k 1,qp,div_pos (mul_pos qp (hk 2)) (hk 1),
    div_mul_cancel₀ _ (add_pos (hk 3) (hk 4)).ne',div_mul_cancel₀ _ (hk 1).ne'⟩

structure Rows (k : Nine.Rates) (m g j : ℝ) (b : Params k) (y f : Species) : Prop where
  v : V f = k 7*(D y-V y)-k 10*y 7-m*V y
  d : D f = g*(T y-D y)+k 6*(V y-D y)-k 10*y 7-(m+j)*D y
  t : T f = (k 3+k 4)*(Z b.q y-T y)-k 10*y 7-m*T y
  z : Z b.q f = k 1*(W b.q b.a y-Z b.q y) + k 2*(1-b.q)*(T y-Z b.q y) +
    b.q*k 2*(V y-Z b.q y)-k 10*y 7-m*Z b.q y
  w : W b.q b.a f = k 0*(Z b.q y-W b.q b.a y)-(k 10+b.a*k 0)*y 7-m*W b.q b.a y

theorem algebra (b : Params k) (y f : Species) (g j : ℝ)
    (mass : y 0+y 1+y 2+y 3+y 5+y 7 = 0)
    (va : V f = k 7*y 5-k 10*y 7-m*V y)
    (ca : f 5 = g*y 3-j*D y-(k 6+k 7+m)*y 5)
    (pa : T f = k 4*y 2-k 10*y 7-m*T y)
    (ta : f 2 = k 2*y 1-(k 3+k 4+m)*y 2)
    (aa : f 0+f 7 = -k 0*y 0+k 1*y 1-m*(y 0+y 7)) :
    Rows k m g j b y f := by
  have e : Z b.q f = b.q*k 2*y 1-k 10*y 7-m*Z b.q y := by
    unfold Z
    linear_combination pa + b.q * ta - y 2 * b.qt
  constructor
  · unfold D; linarith only [va]
  · unfold T D; linarith only [va,show f 5 = g*y 3-j*(V y+y 5)-(k 6+k 7+m)*y 5 from ca]
  · unfold Z
    linear_combination pa - y 2 * b.qt
  · unfold W Z T D at *
    linear_combination e + b.q*k 2*mass + (y 0+y 7)*b.atest
  · unfold W
    linear_combination e - b.a*aa - y 1*b.atest

#print axioms algebra

set_option maxHeartbeats 600000 in
theorem rows (b : Params k) (hm : 0 < m) (hp : Growth.PositiveSteady k m E R p)
    (hx : envzCons x = ![E,R]) (s : ℝ) :
    Rows k m (k 5*x 4) (k 5*p 3) b (s • (x-p)) (s • velocity k m E R x) := by
  have eq := hx.trans (Critical.equilibrium_totals hm p hp.2).symm
  have e : x 0+x 1+x 2+x 3+x 5+x 7 = p 0+p 1+p 2+p 3+p 5+p 7 := congrFun eq 0
  have r : x 4+x 5+x 6+x 7 = p 4+p 5+p 6+p 7 := congrFun eq 1
  have z : velocity k m E R p = 0 := funext hp.2
  rw [← sub_zero (velocity k m E R x),← z]
  apply algebra
  all_goals simp only [T,D,V,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  · linear_combination s * e
  all_goals simp [velocity,envz_field]
  · ring
  · linear_combination s * k 5 * p 3 * r
  all_goals ring

#print axioms rows

end
end GlobalEnvZ.Crossing
