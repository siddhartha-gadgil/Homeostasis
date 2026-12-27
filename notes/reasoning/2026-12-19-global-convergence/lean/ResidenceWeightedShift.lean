import ResidenceWeightedGap
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

def freed (x : State) (s : ℝ) := x 1+(1-s)*x 0

def shiftState (x : State) (s : ℝ) : State :=
  ![s*x 0,freed x s,x 2,x 3,x 4,x 5,x 6,x 7]

def shiftRates (k : Fin 11 → ℝ) (x : State) (m s : ℝ) : Fin 11 → ℝ :=
  ![(k 0+m*(1-s))/s,k 1*x 1/freed x s,k 2*x 1/freed x s,k 3,k 4,k 5,k 6,k 7,
    k 8/s,k 9,k 10]

variable {s : ℝ}

set_option maxHeartbeats 650000 in
theorem shift_steady (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hx : Growth.PositiveSteady k m E R x) (hs : 0 < s) (hu : s ≤ 1) :
    (∀ i, 0 < shiftRates k x m s i) ∧
    Growth.PositiveSteady (shiftRates k x m s) m E R (shiftState x s) := by
  have hp := hx.1 0
  have f : 0 < freed x s := add_pos_of_pos_of_nonneg (hx.1 1)
    (mul_nonneg (sub_nonneg.mpr hu) hp.le)
  have a := add_pos_of_pos_of_nonneg (hk 0) (mul_nonneg hm (sub_nonneg.mpr hu))
  refine ⟨?_,⟨?_,?_⟩⟩
  · intro i
    fin_cases i <;> norm_num [shiftRates] <;> first
      | apply hk
      | exact div_pos a hs
      | exact div_pos (mul_pos (hk 1) (hx.1 1)) f
      | exact div_pos (mul_pos (hk 2) (hx.1 1)) f
      | exact div_pos (hk 8) hs
  · intro i
    fin_cases i <;> norm_num [shiftState] <;> first | apply hx.1 | exact f | exact mul_pos hs hp
  have aa : (k 0+m*(1-s))/s*(s*x 0) = (k 0+m*(1-s))*x 0 := by field_simp
  have b : k 8/s*(s*x 0) = k 8*x 0 := by field_simp
  intro i
  have e := hx.2 i
  fin_cases i <;> norm_num [shiftRates,shiftState,envz_field,aa,b,div_mul_cancel₀ _ f.ne'] at e ⊢ <;>
    first | exact e | (unfold freed; linarith only [e]) | linarith only [e]

#print axioms shift_steady
end
end GlobalEnvZ.Residence
