import ResidenceExchangePool
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

set_option maxHeartbeats 1600000 in
theorem exchange_example :
    ∃ k x, (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 70 x ∧ envzCons x = ![1,70] ∧
      x 6+x 7 = 18 ∧ x 0 < 16*x 7 ∧
      3.8 < Sensor.ratio k ∧ 5*(k 9+k 10) < ceiling (k 2) (k 3) (k 4) (k 7) ∧
      18 < 8*(1+part x*Sensor.ratio k) ∧ Cut.ClassGlobal k 1 1 70 := by
  let k : Fin 11 → ℝ := ![563,22,4585/54,1,4583,4502*0.005/(0.41*51.995),1,4500,510/17.7,1,15]
  let x : State := ![0.01,0.27,0.005,0.41,51.995,0.005,17.7,0.30]
  have hk : ∀ i, 0 < k i := by intro i; fin_cases i <;> norm_num [k]
  have hx : Growth.PositiveSteady k 1 1 70 x := by
    constructor
    · intro i; fin_cases i <;> norm_num [x]
    unfold Growth.Steady
    rw [envz_field]
    intro i; fin_cases i <;> norm_num [k,x]
  have tx : envzCons x = ![1,70] := by ext i; fin_cases i <;> norm_num [envzCons,x]
  have hp : x 6+x 7 = 18 := by norm_num [x]
  refine ⟨k,x,hk,hx,tx,hp,?_,?_,?_,?_,?_⟩
  · norm_num [x]
  · norm_num [Sensor.ratio,k]
  · norm_num [ceiling,k]
  · norm_num [part,x,Sensor.ratio,k,min_def]
  apply exchange_pool hk (by norm_num) (by norm_num) hx tx hp (Z := 2.4) <;>
    norm_num [Sensor.ratio,productive,k,min_def]

#print axioms exchange_example
end
end GlobalEnvZ.Residence
