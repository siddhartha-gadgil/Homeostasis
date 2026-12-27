import ResidenceDemandBand
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

set_option maxHeartbeats 1600000 in
theorem demand_example :
    ∃ k x, (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 x ∧ envzCons x = ![1,35] ∧
      x 6+x 7 = 8.5 ∧ x 7 = 99*x 0 ∧
      10 < Sensor.ratio k ∧ 10*(k 9+k 10) < ceiling (k 2) (k 3) (k 4) (k 7) ∧
      1 < part x*Sensor.ratio k ∧ Cut.ClassGlobal k 1 1 35 := by
  let k : Fin 11 → ℝ := ![707.3,0.9,8504.99/897,1,8502.99,8502.99/26.499,1,8500.99,
    1.9*99/8.401,0.89,0.01]
  let x : State := ![0.001,0.897,0.001,0.001,26.499,0.001,8.401,0.099]
  have hk : ∀ i, 0 < k i := by intro i; fin_cases i <;> norm_num [k]
  have hx : Growth.PositiveSteady k 1 1 35 x := by
    constructor
    · intro i; fin_cases i <;> norm_num [x]
    unfold Growth.Steady
    rw [envz_field]
    intro i; fin_cases i <;> norm_num [k,x]
  have tx : envzCons x = ![1,35] := by ext i; fin_cases i <;> norm_num [envzCons,x]
  have hp : x 6+x 7 = 8.5 := by norm_num [x]
  refine ⟨k,x,hk,hx,tx,hp,?_,?_,?_,?_,?_⟩
  · norm_num [x]
  · norm_num [Sensor.ratio,k]
  · norm_num [ceiling,k]
  · norm_num [part,x,Sensor.ratio,k,min_def]
  apply demand_band hk (by norm_num) (by norm_num) hx tx hp (Z := 2.4) <;>
    norm_num [productive,k,min_def]

#print axioms demand_example
end
end GlobalEnvZ.Residence
