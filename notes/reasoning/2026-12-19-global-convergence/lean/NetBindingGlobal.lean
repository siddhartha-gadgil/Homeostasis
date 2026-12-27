import NetBindingReserve
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

theorem binding_bounds (st : Stationary k m μ) (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hr : 0 < R) {B : ℝ} (cap : (1+m*boundCost k m R)*E ≤ m*deliveryTime k R*B)
    {x : pool E R} (hx : x ∈ μ.support) :
    R-B ≤ x.val 4 ∧ x.val 6 ≤ B := by
  have nn : ∀ i, 0 ≤ x.val i := x.property.1
  have rx : x.val 4+x.val 5+x.val 6+x.val 7 = R := congrFun x.property.2 1
  have pc : 0 < cycle k := by
    have := hk 2
    have := hk 3
    have := hk 4
    have := hk 7
    unfold cycle; positivity
  have ps := pc.trans (cost_small hk hm hr).2
  have h := le_of_mul_le_mul_left ((binding_reserve st hk hm hr hx).trans cap) (mul_pos hm ps)
  constructor <;> linarith only [rx,h,nn 5,nn 7]

theorem binding_donor (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) (a : Prices k p) (b : Weights)
    {B : ℝ} (pb : 0 < B) (cap : (1+m*boundCost k m R)*E ≤ m*deliveryTime k R*B)
    (low : DonorVertex a m b (R-B) 0) (high : DonorVertex a m b (R-B) B) :
    Robust.good (k,m,E,R) := by
  apply donor_on hk hm he hr hp a b
  intro μ pr st x hx
  obtain ⟨h,u⟩ := binding_bounds st hk hm hr cap hx
  exact donor_nonneg hk pb h (x.property.1 6) u low high

theorem binding_triangle (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) (a : Prices k p) (b : Weights)
    {B : ℝ} (pb : 0 < B) (cap : (1+m*boundCost k m R)*E ≤ m*deliveryTime k R*B)
    (empty : Vertex a m b (R-B) 0) (left : Vertex a m b R 0)
    (corner : Vertex a m b (R-B) B) : Robust.good (k,m,E,R) := by
  apply joint_on hk hm he hr hp a b
  intro μ pr st x hx
  have nn : ∀ i, 0 ≤ x.val i := x.property.1
  have rx : x.val 4+x.val 5+x.val 6+x.val 7 = R := congrFun x.property.2 1
  exact reserved_triangle a b pb empty left corner (binding_bounds st hk hm hr cap hx).1
    (nn 6) (by linarith only [rx,nn 5,nn 7])

#print axioms binding_bounds
#print axioms binding_donor
#print axioms binding_triangle
end
end GlobalEnvZ.Crossing.Net
