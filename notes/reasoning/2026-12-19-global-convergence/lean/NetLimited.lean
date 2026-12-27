import NetTrapezoid
import NetPivots
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


namespace Limited
def rates : Nine.Rates := ![0.1,0.211,135.46,1,133.46,134.2/95.888,1,132.2,24/13,1,10]
def state : Species := ![0.01,1,1,0.26,368.8,1,130,0.2]
def prices : Prices rates state :=
  ⟨132.2*368.8/134.2,1300/2.4,by norm_num,by norm_num,by norm_num [rates,state],
    by norm_num [rates,state]⟩
def weights : Weights := ⟨310000,420,301⟩

set_option maxHeartbeats 1600000 in
theorem outside (w : Weights) : ¬ (Vertex prices 1 w 0 0 ∧ Vertex prices 1 w 500 0 ∧
    Vertex prices 1 w 0 500) := by
  rintro ⟨empty,left,right⟩
  have x := empty 1 0 0 0 0
  have y := empty 0 1 0 0 0
  have u := empty 0 0 1 0 0
  have l := left 0.148 1 4.714 (-1.575) 0.541
  have r := right 0.169 1 0.97 0.956 0.091
  norm_num [loss,Prices.first,Prices.last,prices,rates] at x y u l r
  linarith only [x,y,u,l,r]

set_option maxHeartbeats 2000000 in
theorem limited_global :
    Growth.PositiveSteady rates 1 3.47 500 state ∧
    35*(3.47:ℝ) ≤ 500 ∧ V state = 0.2604*500 ∧ state 7 = 20*state 0 ∧
    Robust.good (rates,1,3.47,500) := by
  have hk : ∀ i, 0 < rates i := by intro i; fin_cases i <;> norm_num [rates]
  have hp : Growth.PositiveSteady rates 1 3.47 500 state := by
    constructor
    · intro i; fin_cases i <;> norm_num [state]
    intro i
    change velocity rates 1 3.47 500 state i = 0
    fin_cases i <;> norm_num [velocity,envz_field,rates,state]
  refine ⟨hp,by norm_num,by norm_num [V,state],by norm_num [state],
    limited hk (by norm_num) (by norm_num) (by norm_num) hp prices weights
      (B := 160) (by norm_num) (by norm_num [cycle,rates])
      (vertex ?_) (vertex ?_) (vertex ?_) (vertex ?_)⟩
  all_goals norm_num [Check,Pivots,Prices.first,Prices.last,prices,rates,weights]

end Limited
#print axioms Limited.outside
#print axioms Limited.limited_global
end
end GlobalEnvZ.Crossing.Net
