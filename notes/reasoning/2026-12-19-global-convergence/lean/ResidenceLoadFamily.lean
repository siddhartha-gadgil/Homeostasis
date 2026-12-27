import ResidenceLoadKinetic
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

def largeState (n : ℝ) : State :=
  ![0.001,0.01,0.01,0.959,3*n-0.01,0.01,n-0.01,0.01]

def largeRates (n : ℝ) : Fin 11 → ℝ :=
  ![700,71.1,100*n+118.9,1,100*n+116.9,(n+0.22)/(0.959*(3*n-0.01)),1,
    100*n+20,220/(n-0.01),1,20]

set_option maxHeartbeats 1000000 in
theorem large_family {n : ℝ} (hn : 26 ≤ n) :
    let k := largeRates n
    let x := largeState n
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 (4*n) x ∧
    x 6+x 7 = n ∧ x 7 = 10*x 0 ∧ 0.95 < x 3 ∧ 23+3*k 8*n ≤ k 0 ∧
    Cut.ClassGlobal k 1 1 (4*n) := by
  have n0 : 0 < n := by linarith
  have r : 0 < 3*n-0.01 := by linarith
  have y : 0 < n-0.01 := by linarith
  have r' : 0 < n*3-0.01 := by linarith
  have y' : 0 < n*100-1 := by linarith
  have hk : ∀ i, 0 < largeRates n i := by
    intro i; fin_cases i <;> simp [largeRates] <;> first | positivity | linarith
  have hx : Growth.PositiveSteady (largeRates n) 1 1 (4*n) (largeState n) := by
    constructor
    · intro i; fin_cases i <;> norm_num [largeState] <;> linarith
    unfold Growth.Steady
    rw [envz_field]
    intro i; fin_cases i <;> simp [largeRates,largeState] <;> field_simp <;> ring
  have tx : envzCons (largeState n) = ![1,4*n] := by
    ext i; fin_cases i <;> norm_num [envzCons,largeState]; ring
  have eq : largeState n 6+largeState n 7 = n := by norm_num [largeState]
  have rel : 23+3*largeRates n 8*n ≤ largeRates n 0 := by
    norm_num [largeRates]
    field_simp
    linarith
  refine ⟨hk,hx,eq,by norm_num [largeState],by norm_num [largeState],rel,?_⟩
  apply load_kinetic hk zero_le_one zero_lt_one hx tx (by linarith)
    (by linarith only [eq,hn]) (by linarith only [eq,hn]) (by norm_num [largeRates])
  rw [eq,mul_one]
  exact rel

#print axioms large_family
end
end GlobalEnvZ.Residence
