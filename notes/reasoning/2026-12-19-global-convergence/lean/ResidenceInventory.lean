import ResidenceDemandBand
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

def needC (k : Fin 11 → ℝ) (m L : ℝ) := m*L/k 7

def needP (k : Fin 11 → ℝ) (m R L : ℝ) :=
  (k 6+k 7+m)*needC k m L/(k 5*(R-L-needC k m L))

def needT (k : Fin 11 → ℝ) (m R L : ℝ) :=
  ((k 7+m)*needC k m L+m*needP k m R L)/k 4

def needZ (k : Fin 11 → ℝ) (m R L : ℝ) :=
  (k 3+k 4+m)*needT k m R L/k 2

def need (k : Fin 11 → ℝ) (m R L : ℝ) :=
  needC k m L+needP k m R L+needT k m R L+needZ k m R L

theorem inventory (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    {L : ℝ} (low : L ≤ x 6+x 7) :
    needC k m L < x 5 ∧ 0 < R-L-needC k m L ∧ needP k m R L < x 3 ∧
      needT k m R L < x 2 ∧ needZ k m R L < x 1 ∧ need k m R L < E := by
  have t : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun tx 0
  have r : x 4+x 5+x 6+x 7 = R := congrFun tx 1
  have a := hx.2 2
  have b := hx.2 3
  have c := hx.2 5
  have d := hx.2 6
  have e := hx.2 7
  norm_num [envz_field] at a b c d e
  have cc : needC k m L < x 5 := by
    rw [needC,div_lt_iff₀ (hk 7)]
    linarith only [d,e,mul_pos (hk 10) (hx.1 7),mul_le_mul_of_nonneg_left low hm]
  have rr : x 4 < R-L-needC k m L := by linarith only [cc,r,low]
  have rp := (hx.1 4).trans rr
  have pp : needP k m R L < x 3 := by
    rw [needP,div_lt_iff₀ (mul_pos (hk 5) rp)]
    linarith only [c,mul_lt_mul_of_pos_left cc
      (add_pos_of_pos_of_nonneg (add_pos (hk 6) (hk 7)) hm),
      mul_lt_mul_of_pos_left rr (mul_pos (hk 5) (hx.1 3))]
  have tt : needT k m R L < x 2 := by
    rw [needT,div_lt_iff₀ (hk 4)]
    linarith only [b,c,mul_lt_mul_of_pos_left cc (add_pos_of_pos_of_nonneg (hk 7) hm),
      mul_le_mul_of_nonneg_left pp.le hm]
  have zz : needZ k m R L < x 1 := by
    rw [needZ,div_lt_iff₀ (hk 2)]
    linarith only [a,mul_lt_mul_of_pos_left tt
      (add_pos_of_pos_of_nonneg (add_pos (hk 3) (hk 4)) hm)]
  refine ⟨cc,rp,pp,tt,zz,?_⟩
  unfold need
  linarith only [cc,pp,tt,zz,t,hx.1 0,hx.1 7]

#print axioms inventory
end
end GlobalEnvZ.Residence
