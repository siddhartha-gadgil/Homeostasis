import NetCapacity
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
local notation "Obs" => C(pool E R,ℝ)

theorem trapezoid {B r y : ℝ} (a : Prices k p) (b : Weights) (pb : 0 < B)
    (empty : Vertex a m b 0 0) (left : Vertex a m b R 0)
    (upper : Vertex a m b 0 B) (corner : Vertex a m b (R-B) B)
    (nr : 0 ≤ r) (ny : 0 ≤ y) (cap : y ≤ B) (l : r+y ≤ R) : Vertex a m b r y := by
  intro X Y U C H
  let f := fun r y => loss a m b r y X Y U C H
  have lo : 0 ≤ f 0 y := by
    apply nonneg_of_mul_nonneg_right _ pb
    rw [show B*f 0 y = (B-y)*f 0 0+y*f 0 B by unfold f loss; ring]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr cap) (empty ..)) (mul_nonneg ny (upper ..))
  have hi : 0 ≤ f (R-y) y := by
    apply nonneg_of_mul_nonneg_right _ pb
    rw [show B*f (R-y) y = (B-y)*f R 0+y*f (R-B) B by unfold f loss; ring]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr cap) (left ..)) (mul_nonneg ny (corner ..))
  by_cases h : r = 0
  · subst r; exact lo
  have pr : 0 < R-y := by linarith [lt_of_le_of_ne nr (Ne.symm h)]
  change 0 ≤ f r y
  apply nonneg_of_mul_nonneg_right _ pr
  rw [show (R-y)*f r y = (R-y-r)*f 0 y+r*f (R-y) y by unfold f loss; ring]
  exact add_nonneg (mul_nonneg (by linarith) lo) (mul_nonneg nr hi)

def cycle (k : Nine.Rates) := (k 3+k 4)/(k 2*k 4)+1/k 4+1/k 7

theorem limited (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) (a : Prices k p) (b : Weights)
    {B : ℝ} (pb : 0 < B) (cap : E ≤ m*cycle k*B)
    (empty : Vertex a m b 0 0) (left : Vertex a m b R 0)
    (upper : Vertex a m b 0 B) (corner : Vertex a m b (R-B) B) :
    Robust.good (k,m,E,R) := by
  apply joint_on hk hm he hr hp a b
  intro μ pr st x hx
  have nn : ∀ i, 0 ≤ x.val i := x.property.1
  have rx : x.val 4+x.val 5+x.val 6+x.val 7 = R := congrFun x.property.2 1
  apply trapezoid a b pb empty left upper corner (nn 4) (nn 6) _ (by linarith only [rx,nn 5,nn 7])
  have p2 := hk 2
  have p3 := hk 3
  have p4 := hk 4
  have p7 := hk 7
  have pc : 0 < cycle k := by unfold cycle; positivity
  apply le_of_mul_le_mul_left _ (mul_pos hm pc)
  let t := (k 3+k 4)/(k 2*k 4)+1/k 4
  have pt : 0 < t := by unfold t; positivity
  have u : m*(cycle k*(x.val 6+x.val 7)+t*(x.val 3+x.val 5)+(1/k 2)*x.val 2) ≤ E :=
    capacity st hk hm hx
  linarith only [u,cap,mul_nonneg (mul_pos hm pc).le (nn 7),
    mul_nonneg (mul_pos hm pt).le (add_nonneg (nn 3) (nn 5)),
    mul_nonneg (mul_pos hm (one_div_pos.mpr p2)).le (nn 2)]

#print axioms limited
end
end GlobalEnvZ.Crossing.Net
