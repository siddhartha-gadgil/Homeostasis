import ResidenceFamily
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section


def sample : State := ![0.70,0.01,0.01,0.02,25.99,0.01,8.75,0.25]
def constants : Fin 11 → ℝ :=
  ![21,1565,1405,1,1403,14.02/(25.99*0.02),1,1400,5.5/(0.7*8.75),1,20]

theorem example_order :
    let k := constants
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 sample ∧
    envzCons sample = ![1,35] ∧ sample 6+sample 7 = 9 ∧
    k 2*k 4 < k 1*(k 3+k 4) ∧ k 0 ≤ k 9+k 10 ∧
    k 9 < loadRate 1 1 35 (9/35) ∧
    k 9 + 2*(k 9+k 10) < ceiling (k 2) (k 3) (k 4) (k 7) ∧
    sample 0 < 16*sample 7 ∧ Cut.ClassGlobal k 1 1 35 := by
  have hk : ∀ i, 0 < constants i := by intro i; fin_cases i <;> norm_num [constants]
  have hx : Growth.PositiveSteady constants 1 1 35 sample := by
    constructor
    · intro i; fin_cases i <;> norm_num [sample]
    unfold Growth.Steady
    rw [envz_field]
    intro i; fin_cases i <;> norm_num [constants,sample]
  have tx : envzCons sample = ![1,35] := by ext i; fin_cases i <;> norm_num [envzCons,sample]
  refine ⟨hk,hx,tx,?_,?_,?_,?_,?_,?_,?_⟩
  case refine_7 =>
    apply simple _ _ _ _ (9/35) _ hk zero_le_one zero_lt_one hx tx
    all_goals norm_num [constants,sample]
  all_goals norm_num [constants,sample,ceiling,loadRate]

theorem unbounded (M : ℝ) : ∃ u : ℝ, 0 < u ∧ u < 0.01 ∧
    M * state u 0 < state u 7 ∧ Cut.ClassGlobal (rates u) 1 1 35 := by
  obtain ⟨u,hu,h⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 0.01)
    (show 0 < (0.96:ℝ)/(|M|+1) by positivity))
  obtain ⟨a,b⟩ := lt_min_iff.mp h
  refine ⟨u,hu,a,?_,family hu a⟩
  change M*u < 0.96
  linarith only [(lt_div_iff₀ (by positivity : 0 < |M|+1)).mp b,
    mul_le_mul_of_nonneg_right (le_abs_self M) hu.le,hu]

#print axioms example_order
#print axioms unbounded
end
end GlobalEnvZ.Residence
