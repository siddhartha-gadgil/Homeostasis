import ResidenceInventoryPrediction
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

def productionRates (A B k N O v I : ℝ) : Fin 11 → ℝ :=
  ![A,B,28,1,28,v,I,28,k,N,O]

variable {A B b N O v I : ℝ}

theorem production_trial (hB : 3.3 ≤ B) (hv : 0 < v) (bind : I+29 ≤ 3*v) (hb : 0 < b) (hn : 0 < N) (ho : 0 < O)
    (release : 40*B*(1+8.4*b) ≤ A) :
    Trial (productionRates A B b N O v I) 1 1 35 8.4 0.301 0.0344 0.313 0.3354
      0.04 (0.025/(N+O+1)) := by
  have pb : 0 < B := by linarith
  have pa : 0 < A := lt_of_lt_of_le (by positivity) release
  have w : 0 < N+O+1 := by positivity
  have rel := mul_le_mul_of_nonneg_right release w.le
  constructor <;> norm_num [productionRates,weightDen]
  · field_simp
    linarith only [rel,pa,
      mul_pos pa hn,mul_pos pa ho,mul_pos pb hn,mul_pos pb ho,pb,hb,
      mul_pos pb hb,hn,ho]
  · linarith only [rel,mul_pos (mul_pos pb hb) hn,mul_pos (mul_pos pb hb) ho,mul_pos pb hn,mul_pos pb ho,mul_pos pa hn,mul_pos pa ho,mul_pos pb hb,pb,hb,hn,ho,
      mul_le_mul_of_nonneg_right release hn.le,mul_le_mul_of_nonneg_right release ho.le]
  · field_simp
    linarith only [hn,ho]
  linarith only [hv,bind]

#print axioms production_trial
end
end GlobalEnvZ.Residence
