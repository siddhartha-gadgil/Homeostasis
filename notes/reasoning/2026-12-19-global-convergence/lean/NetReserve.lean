import NetTrapezoid
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
local notation "Obs" => C(pool E R,ℝ)

theorem reserve (st : Stationary k m μ) (hk : ∀ i, 0 < k i) (hm : 0 < m)
    {x : pool E R} (hx : x ∈ μ.support) :
    m*cycle k*(R-x.val 4) ≤ (1+m/k 7)*E := by
  have nn : ∀ i, 0 ≤ x.val i := x.property.1
  have tx : x.val 0+x.val 1+x.val 2+x.val 3+x.val 5+x.val 7 = E := congrFun x.property.2 0
  have rx : x.val 4+x.val 5+x.val 6+x.val 7 = R := congrFun x.property.2 1
  have ce : x.val 5 ≤ E := by linarith only [tx,nn 0,nn 1,nn 2,nn 3,nn 7]
  have p2 := hk 2
  have p3 := hk 3
  have p4 := hk 4
  have p7 := hk 7
  let a := (k 3+k 4)/(k 2*k 4)+1/k 4
  have pa : 0 < a := by unfold a; positivity
  have u : m*((a+1/k 7)*(x.val 6+x.val 7)+a*(x.val 3+x.val 5)+(1/k 2)*x.val 2) ≤ E :=
    capacity st hk hm hx
  change m*(a+1/k 7)*(R-x.val 4) ≤ _
  rw [show R-x.val 4 = x.val 5+x.val 6+x.val 7 by linarith only [rx],
    show m/k 7 = m*(1/k 7) by ring]
  linarith only [u,mul_le_mul_of_nonneg_left ce (mul_pos hm (one_div_pos.mpr p7)).le,
    mul_nonneg (mul_pos hm pa).le (nn 3),mul_nonneg (mul_pos hm (one_div_pos.mpr p2)).le (nn 2)]

theorem reserved_triangle {B r y : ℝ} (a : Prices k p) (b : Weights) (pb : 0 < B)
    (empty : Vertex a m b (R-B) 0) (left : Vertex a m b R 0)
    (corner : Vertex a m b (R-B) B)
    (nr : R-B ≤ r) (ny : 0 ≤ y) (l : r+y ≤ R) : Vertex a m b r y := by
  intro X Y U C H
  let f := fun r y => loss a m b r y X Y U C H
  change 0 ≤ f r y
  apply nonneg_of_mul_nonneg_right _ pb
  rw [show B*f r y = (R-(r+y))*f (R-B) 0+(r-(R-B))*f R 0+y*f (R-B) B by
    unfold f loss; ring]
  exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr l) (empty ..))
    (mul_nonneg (sub_nonneg.mpr nr) (left ..))) (mul_nonneg ny (corner ..))

theorem reserved (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) (a : Prices k p) (b : Weights)
    {B : ℝ} (pb : 0 < B) (cap : (1+m/k 7)*E ≤ m*cycle k*B)
    (empty : Vertex a m b (R-B) 0) (left : Vertex a m b R 0)
    (corner : Vertex a m b (R-B) B) : Robust.good (k,m,E,R) := by
  apply joint_on hk hm he hr hp a b
  intro μ pr st x hx
  have nn : ∀ i, 0 ≤ x.val i := x.property.1
  have rx : x.val 4+x.val 5+x.val 6+x.val 7 = R := congrFun x.property.2 1
  have pc : 0 < cycle k := by
    have := hk 2
    have := hk 3
    have := hk 4
    have := hk 7
    unfold cycle; positivity
  have h := le_of_mul_le_mul_left ((reserve st hk hm hx).trans cap) (mul_pos hm pc)
  exact reserved_triangle a b pb empty left corner (by linarith only [h]) (nn 6)
    (by linarith only [rx,nn 5,nn 7])

#print axioms reserve
#print axioms reserved
end
end GlobalEnvZ.Crossing.Net
