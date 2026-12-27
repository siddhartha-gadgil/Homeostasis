import ResidenceExchangeScale
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

theorem exchange_simple (hk : ∀ i, 0 < k i) {g : ℝ}
    (ha : Sensor.ratio k ≤ 2*g)
    (hb : Sensor.ratio k + productive k/(k 9+k 10) ≤ 4*g) :
    exchangeTest k g := by
  have b := hk 1
  have c := hk 2
  have d := hk 3
  have f := hk 4
  have j := hk 7
  have a : 0 < Sensor.ratio k := by unfold Sensor.ratio; positivity
  have eq : Sensor.ratio k*k 1 = productive k := by
    unfold Sensor.ratio productive
    field_simp
  have ht : 1 ≤ productive k*delay k := by
    unfold productive delay
    field_simp
    linarith only [mul_pos c j,mul_pos c f]
  refine ⟨ha, (mul_le_mul_iff_right₀ a).mp ?_⟩
  calc
    _ = Sensor.ratio k + productive k/(k 9+k 10) := by rw [mul_add,mul_one,← mul_div_assoc,eq]
    _ ≤ 4*g := hb
    _ ≤ 2*g*(1+productive k*delay k) := by
      linarith only [mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ g)]
    _ = _ := by
      rw [mul_left_comm (Sensor.ratio k),mul_add (Sensor.ratio k),mul_one_div_cancel a.ne',
        ← mul_assoc (Sensor.ratio k),eq]

#print axioms exchange_simple
end
end GlobalEnvZ.Residence
