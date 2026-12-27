import NetPivots
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


namespace Shared
def rates : Nine.Rates := ![0.1,0.211,135.48,1,133.48,134.2/103.264,1,132.2,24/13,1,10]
def state : Species := ![0.01,1,1,0.28,368.8,1,130,0.2]
def prices : Prices rates state :=
  ⟨132.2*368.8/134.2,1300/2.4,by norm_num,by norm_num,by norm_num [rates,state],
    by norm_num [rates,state]⟩
def weights : Weights := ⟨450000,420,274⟩

set_option maxHeartbeats 1600000 in
theorem three : Vertex prices 1 weights 0 0 ∧ Vertex prices 1 weights 500 0 ∧
    Vertex prices 1 weights 0 500 ∧ ¬ Vertex prices 1 weights 500 500 := by
  refine ⟨vertex ?_,vertex ?_,vertex ?_,fun h => ?_⟩
  case refine_4 =>
    have v := h 0.171 1 4.846 (-1.602) 0.092
    norm_num [loss,Prices.first,Prices.last,prices,rates,weights] at v
  all_goals norm_num [Check,Pivots,Prices.first,Prices.last,prices,rates,weights]

theorem outside (b : Gains rates 1) :
    prices.first 1 < prices.tc 500*(b.donor 1 0)^2+prices.th b 500*(b.g*1+b.w/2*0)^2 := by
  have fj := b.fj
  norm_num [rates] at fj
  have bd : 0.98 ≤ b.donor 1 0 := by
    unfold Gains.donor
    have t := b.nt
    have r := b.nr
    have g := b.ng
    have l := b.nl
    simp only [mul_zero,zero_add,mul_one]
    exact le_add_of_nonneg_of_le (by positivity) (by linarith)
  have nn : 0 ≤ prices.th b 500 := by
    unfold Prices.th
    exact mul_nonneg (mul_nonneg prices.hp.le (by norm_num [rates]))
      (div_nonneg (by norm_num) (by linarith [b.top]))
  apply lt_add_of_lt_of_nonneg _ (mul_nonneg nn (sq_nonneg _))
  norm_num [Prices.first,Prices.tc,prices,rates]
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.98) bd 2]

set_option maxHeartbeats 800000 in
theorem shared_global :
    Growth.PositiveSteady rates 1 3.49 500 state ∧
    35*(3.49:ℝ) ≤ 500 ∧ V state = 0.2604*500 ∧ state 7 = 20*state 0 ∧
    Robust.good (rates,1,3.49,500) := by
  have hk : ∀ i, 0 < rates i := by intro i; fin_cases i <;> norm_num [rates]
  have hp : Growth.PositiveSteady rates 1 3.49 500 state := by
    constructor
    · intro i; fin_cases i <;> norm_num [state]
    intro i
    change velocity rates 1 3.49 500 state i = 0
    fin_cases i <;> norm_num [velocity,envz_field,rates,state]
  exact ⟨hp,by norm_num,by norm_num [V,state],by norm_num [state],
    joint hk (by norm_num) (by norm_num) (by norm_num) hp prices weights
      three.1 three.2.1 three.2.2.1⟩
end Shared
#print axioms Shared.outside
#print axioms Shared.shared_global
end
end GlobalEnvZ.Crossing.Net
