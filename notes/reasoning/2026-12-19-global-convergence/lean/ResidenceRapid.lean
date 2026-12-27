import ResidenceGrowth
import LeanTheory.Design.EnvZScaledBudget
import ResidenceRates
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section

def rapid : State := ![0.76,0.01,0.01,0.01,25.99,0.01,8.8,0.2]
def fastRates : Fin 11 → ℝ :=
  ![5.485/0.76,644.5,1289,1,1287,1287/25.99,1,1285,4.25/(0.76*8.8),1,19.25]

theorem rapid_example :
    let k := fastRates
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 rapid ∧
    envzCons rapid = ![1,35] ∧ rapid 6+rapid 7 = 9 ∧
    1.99 < Sensor.ratio k ∧ ¬ test k 1 35 (9/35) ∧
    k 9 < loadRate 1 1 35 (9/35) ∧
    k 9 + 2*(k 9+k 10) < ceiling (k 2) (k 3) (k 4) (k 7) ∧
    rapid 0 < 16*rapid 7 ∧
    k 9 + (2.4-Sensor.ratio k)*(k 9+k 10) < rapid 6+1 ∧ Cut.ClassGlobal k 1 1 35 := by
  have hk : ∀ i, 0 < fastRates i := by intro i; fin_cases i <;> norm_num [fastRates]
  have hx : Growth.PositiveSteady fastRates 1 1 35 rapid := by
    constructor
    · intro i; fin_cases i <;> norm_num [rapid]
    unfold Growth.Steady
    rw [envz_field]
    intro i; fin_cases i <;> norm_num [fastRates,rapid,test,Sensor.ratio,loadRate,delay]
  have tx : envzCons rapid = ![1,35] := by ext i; fin_cases i <;> norm_num [envzCons,rapid]
  refine ⟨hk,hx,tx,?_,?_,?_,?_,?_,?_,?_,?_⟩
  case refine_8 =>
    apply stimulated _ _ _ _ (9/35) _ hk zero_le_one zero_lt_one hx tx _ _ _ _ 2
    all_goals norm_num [fastRates,rapid,test,Sensor.ratio,loadRate,delay]
  all_goals norm_num [fastRates,rapid,test,Sensor.ratio,ceiling,loadRate]

theorem outside_scaled (G L : ℝ) (hg : Sensor.ratio fastRates ≤ G)
    (hd : Allowance 2.4 G L) :
    fastRates 9 + L*(fastRates 9+fastRates 10) < rapid 6+1 := by
  have h := hd.total
  norm_num [fastRates,rapid,Sensor.ratio] at hg ⊢
  linarith only [hg,h]

#print axioms rapid_example
#print axioms outside_scaled

end
end GlobalEnvZ.Residence
