import ResidenceRelease
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section

def releaseATP : ℝ := 9.4005499/9.5

def releaseState (u : ℝ) : State :=
  ![u,0.0002-u,releaseATP,0.9996-releaseATP,26.5999,0.0001,8.3999,0.0001]

def releaseRates (u : ℝ) : Fin 11 → ℝ :=
  ![8.5+0.0016999/u,(9.5*u+0.0017999)/(0.0002-u),10.5*releaseATP/(0.0002-u),1,8.5,
    8.4010499/(26.5999*(0.9996-releaseATP)),1,84008.499,0.00095/(8.3999*u),0.001,8.499]

set_option maxHeartbeats 1000000 in
theorem release_family {u : ℝ} (hu : 0 < u) (hs : u ≤ 0.00001) :
    let k := releaseRates u
    let x := releaseState u
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 x ∧ envzCons x = ![1,35] ∧
    x 6+x 7 = 8.4 ∧ 4900 < Sensor.ratio k ∧ 10*x 0 ≤ x 7 ∧ Cut.ClassGlobal k 1 1 35 := by
  have hz : 0 < 0.0002-u := by linarith
  have hz2 : 0 < 1-5000*u := by linarith
  have hz3 : 0 < 1/5000-u := by linarith
  have hk : ∀ i, 0 < releaseRates u i := by
    intro i; fin_cases i <;> norm_num [releaseRates,releaseATP] <;> try positivity
    field_simp
    linarith
  have hx : Growth.PositiveSteady (releaseRates u) 1 1 35 (releaseState u) := by
    constructor
    · intro i; fin_cases i <;> norm_num [releaseState,releaseATP] <;> linarith
    unfold Growth.Steady
    rw [envz_field]
    intro i; fin_cases i <;> simp [releaseRates,releaseState,releaseATP] <;> field_simp <;> ring
  have tx : envzCons (releaseState u) = ![1,35] := by
    ext i; fin_cases i <;> norm_num [envzCons,releaseState,releaseATP]
  refine ⟨hk,hx,tx,?_,?_,?_,?_⟩
  · norm_num [releaseState]
  · norm_num [Sensor.ratio,releaseRates,releaseATP]
    field_simp
    linarith
  · norm_num [releaseState]; linarith
  apply release_flux _ _ _ _ 0.24 _ hk zero_le_one zero_lt_one hx tx (by norm_num)
    (by norm_num [releaseState]) le_rfl (by norm_num) _ (hk 4) (step_delay _ hk _ (.inl rfl)).2
  · norm_num [releaseRates]
  norm_num [releaseRates,releaseState]
  field_simp
  linarith

#print axioms release_family
end
end GlobalEnvZ.Residence
