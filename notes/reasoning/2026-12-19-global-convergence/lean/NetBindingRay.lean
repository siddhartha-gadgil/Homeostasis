import NetBindingLimit
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

def LimitCheck (a : Prices k p) (m : ℝ) (b : Weights) (r y : ℝ) :=
  Pivots (a.last m+a.h*k 8*y) (b.x*(k 0+k 1+m)) (k 7+a.c*(exitRate k m+k 5*r))
    (b.u*(k 4+k 7+m)-(k 7)^2/(2*m)) (b.y*(k 2+k 3+m)) (b.x*k 0+a.h*k 8*y)
    (b.x*k 1+b.y*k 2) (b.y*k 7) (b.u*k 7+k 7+a.c*exitRate k m)
    (b.y*(k 3-k 7)+b.u*k 4)

set_option maxHeartbeats 900000 in
theorem scale_vertex {a : Prices k p} {b : Weights} {r y t : ℝ} (ht : 1 ≤ t)
    (old : DonorVertex a m b r y) (lim : LimitCheck a m b r y) :
    DonorVertex (scalePrices a m (show 0 < t by linarith)) m b r y := by
  intro X Y U D H
  have h := five lim X Y U D H
  have l := old X Y U D H
  have pos : 0 < t := by linarith
  apply (mul_nonneg_iff_of_pos_left pos).mp
  have q := add_nonneg l (mul_nonneg (sub_nonneg.mpr ht) h)
  apply q.trans
  apply le_of_eq
  simp [donorLoss,scalePrices,speedUp,Prices.last,exitRate]
  field_simp
  ring

theorem binding_ray (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) (a : Prices k p) (b : Weights)
    {B : ℝ} (pb : 0 < B) (cap : (1+m*boundCost k m R)*E ≤ m*deliveryTime k R*B)
    (last : (1+m/k 7)*E ≤ m*limitTime k m R*B)
    (low : DonorVertex a m b (R-B) 0) (high : DonorVertex a m b (R-B) B)
    (l : LimitCheck a m b (R-B) 0) (u : LimitCheck a m b (R-B) B)
    {t : ℝ} (ht : 1 ≤ t) :
    Growth.PositiveSteady (speedUp k m t) m E R p ∧ Robust.good (speedUp k m t,m,E,R) := by
  obtain ⟨h,f⟩ := scale_steady hk hm hp ht
  exact ⟨f,binding_donor h hm he hr f _ b pb (scale_cap hk hm hr ht cap last)
    (scale_vertex ht low l) (scale_vertex ht high u)⟩

#print axioms scale_vertex
#print axioms binding_ray
end
end GlobalEnvZ.Crossing.Net
