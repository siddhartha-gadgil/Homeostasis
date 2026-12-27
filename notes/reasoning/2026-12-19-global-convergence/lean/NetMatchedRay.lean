import NetMatchedDonor
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
theorem matched_ray (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) (a : Prices k p) (b : Weights)
    {B : ℝ} (pb : 0 < B) (cap : (1+m*boundCost k m R)*E ≤ m*deliveryTime k R*B)
    (last : (1+m/k 7)*E ≤ m*limitTime k m R*B)
    (low : DonorVertex a m b (R-B) 0) (high : DonorVertex a m b (R-B) B)
    (l : LimitCheck a m b (R-B) 0) (u : LimitCheck a m b (R-B) B)
    {t n : ℝ} (ht : 1 ≤ t) (hn : 0 < n) :
    Growth.PositiveSteady (tuneRemoval (speedUp k m t) m n) m E R p ∧ Robust.good (tuneRemoval (speedUp k m t) m n,m,E,R) := by
  obtain ⟨h,f⟩ := scale_steady hk hm hp ht
  exact removal_donor h hm he hr f _ b pb (scale_cap hk hm hr ht cap last)
    (scale_vertex ht low l) (scale_vertex ht high u) hn


namespace Retry
set_option maxHeartbeats 1400000 in
theorem two_parameters {t n : ℝ} (ht : 1 ≤ t) (hn : 0 < n) :
    Growth.PositiveSteady (tuneRemoval (speedUp rates 1 t) 1 n) 1 6.2 21.1 state ∧
      Robust.good (tuneRemoval (speedUp rates 1 t) 1 n,1,6.2,21.1) := by
  have hk : ∀ j, 0 < rates j := by intro j; fin_cases j <;> norm_num [rates]
  have hp : Growth.PositiveSteady rates 1 6.2 21.1 state := by
    constructor
    · intro j; fin_cases j <;> norm_num [state]
    unfold Growth.Steady
    rw [envz_field]
    intro j; fin_cases j <;> norm_num [rates,state]
  refine matched_ray hk (by norm_num) (by norm_num) (by norm_num) hp prices weights
    (B := 9.3) (by norm_num) ?_ ?_ (donor_vertex ?_) (donor_vertex ?_) ?_ ?_ ht hn
  · norm_num [deliveryTime,waitingTime,retryTime,boundCost,rates]
  · norm_num [limitTime,cycle,exitRate,rates]
  all_goals norm_num [LimitCheck,exitRate,DonorCheck,Pivots,Prices.last,prices,rates,weights]


end Retry
#print axioms matched_ray
#print axioms Retry.two_parameters
end
end GlobalEnvZ.Crossing.Net
