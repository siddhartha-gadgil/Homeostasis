import NetBindingRay
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Retry

def rates : Nine.Rates := ![0.1,0.21,11.2,1,9.2,0.16,1,5.2,0.6,1,1]
def state : Species := ![0.1,1,1,3,15,1,5,0.1]
def prices : Prices rates state := by
  refine ⟨65/6,50/3,by norm_num,by norm_num,?_,?_⟩ <;> norm_num [rates,state]
def weights : Weights := ⟨1000,20,15⟩

set_option maxHeartbeats 1600000 in
theorem example_ray {t : ℝ} (ht : 1 ≤ t) :
    Growth.PositiveSteady (speedUp rates 1 t) 1 6.2 21.1 state ∧
      Robust.good (speedUp rates 1 t,1,6.2,21.1) := by
  have hk : ∀ i, 0 < rates i := by intro i; fin_cases i <;> norm_num [rates]
  have hp : Growth.PositiveSteady rates 1 6.2 21.1 state := by
    constructor
    · intro i; fin_cases i <;> norm_num [state]
    unfold Growth.Steady
    rw [envz_field]
    intro i; fin_cases i <;> norm_num [rates,state]
  refine binding_ray hk (by norm_num) (by norm_num) (by norm_num) hp prices weights
    (B := 9.3) (by norm_num) ?_ ?_ (donor_vertex ?_) (donor_vertex ?_) ?_ ?_ ht
  · norm_num [deliveryTime,waitingTime,retryTime,boundCost,rates]
  · norm_num [limitTime,cycle,exitRate,rates]
  all_goals norm_num [LimitCheck,exitRate,DonorCheck,Pivots,Prices.last,prices,rates,weights]

theorem excluded {B : ℝ} (cap : (1+1/rates 7)*6.2 ≤ 1*cycle rates*B)
    (b : Weights) : ¬ DonorVertex prices 1 b (21.1-B) 0 := by
  intro v
  have h := v 0 1 0 (33/13) 0
  norm_num [cycle,donorLoss,Prices.last,prices,rates] at cap h
  linarith only [cap,h]

#print axioms example_ray
#print axioms excluded
end Retry
end
end GlobalEnvZ.Crossing.Net
