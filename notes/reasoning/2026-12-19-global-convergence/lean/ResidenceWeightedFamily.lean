import ResidenceWeightedRelease
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

def smallFlux (P u v : ℝ) := P+v/2*u
def smallF (P u v : ℝ) := 4*(smallFlux P u v+0.45-2*u)

def weightedState (P Q u : ℝ) : State :=
  ![u,0.30,0.25,0.25-2*u,Q-0.2,0.2,P-u,u]

def weightedRates (P Q u v : ℝ) : Fin 11 → ℝ :=
  let J := 5*smallFlux P u v
  let F := smallF P u v
  ![16*P,(16*P+2)*u*10/3,(F+2)*5/6,1,F,
    (J+2)*0.2/((0.25-2*u)*(Q-0.2)),1,J,(1+v)/(P-u),v/2,v/2]

variable {P Q u v : ℝ}

theorem small_limits (hp : 13 ≤ P) (hu : 0 < u) (hb : 100*P*u ≤ v) (hv : v ≤ 1) :
    0 < v ∧ u ≤ 0.001 ∧ P ≤ smallFlux P u v ∧
      4*P ≤ smallF P u v ∧ (smallF P u v+2)*5/6 ≤ 3.6*P ∧
      (16*P+2)*u*10/3 ≤ 60*P*u := by
  have vp := lt_of_lt_of_le (mul_pos (by linarith : 0 < 100*P) hu) hb
  have us : u ≤ 0.001 := by linarith only [mul_le_mul_of_nonneg_right hp hu.le,hb,hv,hu]
  unfold smallF smallFlux
  refine ⟨vp,us,?_,?_,?_,?_⟩ <;>
    linarith only [hp,hu,us,mul_pos vp hu,mul_le_mul_of_nonneg_right hv hu.le,
      mul_le_mul_of_nonneg_right hp hu.le]

set_option maxHeartbeats 1200000 in
theorem weighted_balances (hp : 13 ≤ P) (hq : 13 ≤ Q) (hu : 0 < u)
    (hb : 100*P*u ≤ v) (hv : v ≤ 1) :
    let k := weightedRates P Q u v
    let x := weightedState P Q u
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 (P+Q) x ∧ envzCons x = ![1,P+Q] ∧
      x 6+x 7 = P := by
  obtain ⟨vp,us,j,f,_,_⟩ := small_limits hp hu hb hv
  have p : 0 < P := by linarith
  have r : 0 < Q-0.2 := by linarith
  have y : 0 < P-u := by linarith
  have d : 0 < 0.25-2*u := by linarith
  have j0 := p.trans_le j
  have f0 : 0 < smallF P u v := by linarith
  have r' : 0 < Q*5-1 := by linarith
  have d' : 0 < 1-u*8 := by linarith
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  · intro i; fin_cases i <;> simp [weightedRates] <;> positivity
  · intro i; fin_cases i <;> norm_num [weightedState] <;> linarith
  · unfold Growth.Steady
    rw [envz_field]
    intro i; fin_cases i <;> simp [weightedRates,weightedState,smallF,smallFlux] <;>
      field_simp [r.ne',y.ne',d.ne',r'.ne',d'.ne'] <;> ring
  · ext i; fin_cases i <;> norm_num [envzCons,weightedState] <;> ring
  norm_num [weightedState]

#print axioms small_limits
#print axioms weighted_balances
end
end GlobalEnvZ.Residence
