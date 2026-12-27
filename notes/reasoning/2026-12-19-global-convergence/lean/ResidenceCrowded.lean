import ResidenceRapid
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section

def crowded : State := ![0.41,0.01,0.01,0.01,25.99,0.01,8.45,0.55]
def crowdedRates : Fin 11 → ℝ :=
  ![9.0545/0.41,1001.45,2002.9,1,2000.9,2000.9/25.99,1,1998.9,12.089/(0.41*8.45),1,19.98]

theorem crowded_example :
    let k := crowdedRates
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 crowded ∧
    envzCons crowded = ![1,35] ∧ crowded 6+crowded 7 = 9 ∧
    1.99 < Sensor.ratio k ∧ ¬ test k 1 35 (9/35) ∧
    k 9 < loadRate 1 1 35 (9/35) ∧
    k 9 + 2*(k 9+k 10) < ceiling (k 2) (k 3) (k 4) (k 7) ∧
    crowded 0+crowded 1 < crowded 7 ∧
    k 9 + (2.4-Sensor.ratio k)*(k 9+k 10) < crowded 6+1 ∧ Cut.ClassGlobal k 1 1 35 := by
  have hk : ∀ i, 0 < crowdedRates i := by intro i; fin_cases i <;> norm_num [crowdedRates]
  have hx : Growth.PositiveSteady crowdedRates 1 1 35 crowded := by
    constructor
    · intro i; fin_cases i <;> norm_num [crowded]
    unfold Growth.Steady
    rw [envz_field]
    intro i; fin_cases i <;> norm_num [crowdedRates,crowded,test,Sensor.ratio,loadRate,delay]
  have tx : envzCons crowded = ![1,35] := by ext i; fin_cases i <;> norm_num [envzCons,crowded]
  refine ⟨hk,hx,tx,?_,?_,?_,?_,?_,?_,?_,?_⟩
  case refine_8 =>
    apply stimulated _ _ _ _ (9/35) _ hk zero_le_one zero_lt_one hx tx _ _ _ _ 2
    all_goals norm_num [crowdedRates,crowded,test,Sensor.ratio,loadRate,delay]
  all_goals norm_num [crowdedRates,crowded,test,Sensor.ratio,ceiling,loadRate]

theorem crowded_outside (G L : ℝ) (hg : Sensor.ratio crowdedRates ≤ G)
    (hd : Allowance 2.4 G L) :
    crowdedRates 9 + L*(crowdedRates 9+crowdedRates 10) < crowded 6+1 := by
  have h := hd.total
  norm_num [crowdedRates,crowded,Sensor.ratio] at hg ⊢
  linarith only [hg,h]

#print axioms crowded_example
#print axioms crowded_outside
end
end GlobalEnvZ.Residence
