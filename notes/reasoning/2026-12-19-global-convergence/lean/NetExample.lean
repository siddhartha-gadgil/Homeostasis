import NetQuadratic
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


namespace HighOccupancy
def rates : Nine.Rates := ![0.1,0.211,145.2,1,143.2,134.2/3688,1,132.2,24/13,1,10]
def state : Species := ![0.01,1,1,10,368.8,1,130,0.2]

def prices : Prices rates state :=
  ⟨132.2*368.8/134.2,1300/2.4,by norm_num,by norm_num,by norm_num [rates,state],
    by norm_num [rates,state]⟩

def gains : Gains rates 1 := by
  refine ⟨1,1,1,1,0.1,0.22,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> norm_num [rates]

theorem test : Dominates prices gains 500 := by
  intro d e _ _ h
  norm_num [Prices.tc,Prices.th,Prices.first,Prices.last,Gains.donor,prices,gains,rates]
  linarith only [h,sq_nonneg (d-e),sq_nonneg d,sq_nonneg e]

set_option maxHeartbeats 800000 in
theorem example_global :
    Growth.PositiveSteady rates 1 13.21 500 state ∧
    35*(13.21:ℝ) ≤ 500 ∧ (0.24:ℝ)*500 ≤ V state ∧ V state ≤ 0.30*500 ∧
    16*state 7 > state 0 ∧
    (∀ Y : ℝ, state 6 ≤ Y → 1+state 6/state 7 < Y/(8*state 0)) ∧
    Robust.good (rates,1,13.21,500) := by
  have hk : ∀ i, 0 < rates i := by intro i; fin_cases i <;> norm_num [rates]
  have hp : Growth.PositiveSteady rates 1 13.21 500 state := by
    constructor
    · intro i; fin_cases i <;> norm_num [state]
    intro i
    change velocity rates 1 13.21 500 state i = 0
    fin_cases i <;> norm_num [velocity,envz_field,rates,state]
  refine ⟨hp,?_,?_,?_,?_,?_,quadratic hk (by norm_num) (by norm_num) (by norm_num)
    hp prices gains test⟩ <;> norm_num [V,state]
  intro Y hy
  linarith

end HighOccupancy
#print axioms HighOccupancy.example_global
end
end GlobalEnvZ.Crossing.Net
