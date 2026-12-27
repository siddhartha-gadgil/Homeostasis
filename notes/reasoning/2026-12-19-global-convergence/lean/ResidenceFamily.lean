import ResidenceOrdering
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section


def state (u : ℝ) : State := ![u,0.01-u,0.01,0.01,25.99,0.01,8.04,0.96]
def rates (u : ℝ) : Fin 11 → ℝ :=
  ![10/u,(10.96+u)/(0.01-u),10/(0.01-u),1,998,998/25.99,1,996,6.72/(8.04*u),5,1]

set_option maxHeartbeats 800000 in
theorem balances {u : ℝ} (hu : 0 < u) (hs : u < 0.01) :
    (∀ i, 0 < rates u i) ∧ Growth.PositiveSteady (rates u) 1 1 35 (state u) ∧
    envzCons (state u) = ![1,35] := by
  have h := sub_pos.mpr hs
  have h1 : 0 < 1-100*u := by linarith
  have h2 : 0 < 1-u*100 := by linarith
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro i
    fin_cases i <;> norm_num [rates] <;> field_simp <;> linarith
  · intro i
    fin_cases i <;> norm_num [state] <;> linarith
  · unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> simp [state,rates] <;> field_simp <;> ring
  ext i
  fin_cases i <;> norm_num [envzCons,state]

theorem family {u : ℝ} (hu : 0 < u) (hs : u < 0.01) :
    Cut.ClassGlobal (rates u) 1 1 35 := by
  obtain ⟨hk,hx,tx⟩ := balances hu hs
  have h := sub_pos.mpr hs
  apply ordering _ _ _ _ (9/35) _ hk zero_le_one zero_lt_one hx tx
  all_goals norm_num [state,rates]
  all_goals have h1 : 0 < 1-100*u := by linarith
  all_goals field_simp; linarith

theorem separates {u : ℝ} (hu : 0 < u) (hs : u < 0.01) :
    let k := rates u
    let x := state u
    Sensor.ratio k < 1 ∧ k 9 < loadRate 1 1 35 (9/35) ∧
    k 9 + 2*(k 9+k 10) < ceiling (k 2) (k 3) (k 4) (k 7) ∧
    96*x 0 < x 7 ∧ k 10 + 2*k 9 < k 0 := by
  have h : 0 < 1-100*u := by linarith
  have h' : 0 < 1-u*100 := by linarith
  have d := sub_pos.mpr hs
  dsimp only
  constructor
  · unfold Sensor.ratio
    apply (div_lt_one (mul_pos ((balances hu hs).1 1)
      (add_pos ((balances hu hs).1 3) ((balances hu hs).1 4)))).mpr
    norm_num [rates]
    field_simp
    linarith
  refine ⟨by norm_num [rates,loadRate],?_,by norm_num [state]; linarith,?_⟩
  · have hk := (balances hu hs).1
    unfold ceiling
    rw [lt_div_iff₀ (add_pos (mul_pos (add_pos (add_pos (hk 2) (hk 3)) (hk 4)) (hk 7))
      (mul_pos (hk 2) (hk 4)))]
    norm_num [rates]
    field_simp
    linarith
  norm_num [rates]
  field_simp
  linarith

#print axioms separates
#print axioms balances
#print axioms family
end
end GlobalEnvZ.Residence
