import ResidenceOrderingFree
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section


def oddsState (u : ℝ) : State := ![2*u,5*u,10/11,1/11-9*u,26-u,u,9-u,u]
def oddsRates (u : ℝ) : Fin 11 → ℝ :=
  ![10,4.6,24/(11*u),1,10,(99+110*u)/((26-u)*(1-99*u)),1,(9+8*u)/u,9.5/(9-u),10,8]

set_option maxHeartbeats 800000 in
theorem odds_family {u : ℝ} (hu : 0 < u) (hs : u < 0.01) :
    let k := oddsRates u
    let x := oddsState u
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 x ∧ envzCons x = ![1,35] ∧
    x 6+x 7 = 9 ∧ 0.4 < Sensor.ratio k*u ∧ Cut.ClassGlobal k 1 1 35 := by
  have hy : 0 < 9-u := by linarith
  have hr : 0 < 26-u := by linarith
  have hp : 0 < 1/11-9*u := by linarith
  have hp' : 0 < 1-99*u := by linarith
  have h2 : 0 < 1-u*99 := by linarith
  have hk : ∀ i, 0 < oddsRates u i := by
    intro i; fin_cases i <;> norm_num [oddsRates] <;> field_simp <;> linarith
  have hx : Growth.PositiveSteady (oddsRates u) 1 1 35 (oddsState u) := by
    constructor
    · intro i; fin_cases i <;> norm_num [oddsState] <;> linarith
    unfold Growth.Steady
    rw [envz_field]
    intro i; fin_cases i <;> simp [oddsRates,oddsState] <;> field_simp <;> ring
  have tx : envzCons (oddsState u) = ![1,35] := by
    ext i; fin_cases i <;> norm_num [envzCons,oddsState] <;> ring
  refine ⟨hk,hx,tx,?_,?_,?_⟩
  · simp [oddsState]
  · norm_num [Sensor.ratio,oddsRates]
    field_simp
    norm_num
  apply three_rates _ _ _ _ (9/35) _ hk zero_le_one zero_lt_one hx tx
  all_goals norm_num [oddsState,oddsRates]
  field_simp
  linarith

theorem odds_unbounded (M : ℝ) : ∃ u : ℝ, 0 < u ∧ u < 0.01 ∧
    M < Sensor.ratio (oddsRates u) ∧ Cut.ClassGlobal (oddsRates u) 1 1 35 := by
  obtain ⟨u,hu,h⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 0.01)
    (show 0 < (0.4:ℝ)/(|M|+1) by positivity))
  obtain ⟨a,b⟩ := lt_min_iff.mp h
  obtain ⟨_,_,_,_,c,d⟩ := odds_family hu a
  refine ⟨u,hu,a,?_,d⟩
  apply lt_of_mul_lt_mul_right _ hu.le
  linarith only [c,(lt_div_iff₀ (by positivity : 0 < |M|+1)).mp b,
    mul_le_mul_of_nonneg_right (le_abs_self M) hu.le,hu]

#print axioms odds_family
#print axioms odds_unbounded
end
end GlobalEnvZ.Residence
