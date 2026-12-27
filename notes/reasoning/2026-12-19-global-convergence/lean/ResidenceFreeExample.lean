import ResidenceOrderingFree
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section


def excess : State :=
  ![5.2/3280,1/3280,0.91,0.0875,26-1/3280,1/3280,9-1/3280,1/3280]

def excessRates : Fin 11 → ℝ :=
  ![10,58.2,35817.6,1,10,29562/(3280*(26-1/3280)*0.0875),1,29560,
    51/(5.2*(9-1/3280)),10,40]

set_option maxHeartbeats 800000 in
theorem excess_example :
    let k := excessRates
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 excess ∧
    envzCons excess = ![1,35] ∧ excess 6+excess 7 = 9 ∧
    500 < Sensor.ratio k ∧ ¬ removalTest k 1 1 35 (9/35) ∧
    ¬ turnoverTest k 35 ∧ excess 0 < 16*excess 7 ∧ Cut.ClassGlobal k 1 1 35 := by
  have hk : ∀ i, 0 < excessRates i := by intro i; fin_cases i <;> norm_num [excessRates]
  have hx : Growth.PositiveSteady excessRates 1 1 35 excess := by
    constructor
    · intro i; fin_cases i <;> norm_num [excess]
    unfold Growth.Steady
    rw [envz_field]
    intro i; fin_cases i <;> norm_num [excessRates,excess]
  have tx : envzCons excess = ![1,35] := by ext i; fin_cases i <;> norm_num [envzCons,excess]
  refine ⟨hk,hx,tx,?_,?_,?_,?_,?_,?_⟩
  case refine_6 =>
    apply three_rates _ _ _ _ (9/35) _ hk zero_le_one zero_lt_one hx tx
    all_goals norm_num [excessRates,excess]
  all_goals norm_num [excessRates,excess,Sensor.ratio,removalTest,turnoverTest,
    ceiling,loadRate,max_def]

theorem outside_time (c G : ℝ) (hg : 0 ≤ G)
    (hb : 1 ≤ 2*(1/Sensor.ratio excessRates)+c) :
    ¬ timeTest excessRates 1 35 (9/35) c G := by
  norm_num [timeTest,excessRates,Sensor.ratio] at hb ⊢
  linarith only [hg,hb]

#print axioms excess_example
#print axioms outside_time
end
end GlobalEnvZ.Residence
