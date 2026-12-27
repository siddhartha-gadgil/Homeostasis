import ResidenceWeightedLimit
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

theorem separation {P Q : ℝ} (hp : 13 ≤ P) (hq : 13 ≤ Q) :
    ∃ k x, (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 (P+Q) x ∧ x 6+x 7 = P ∧
      1 < k 8*k 1*(5*(P+Q)+1) ∧
      (∀ G Y, 0 ≤ G → 0 ≤ Y → 4*(2+G) ≤ P → G < Sensor.ratio k ∧ ¬ twinTest k G Y) ∧
      Cut.ClassGlobal k 1 1 (P+Q) := by
  obtain ⟨k,x,hk,hx,eq,a,t,b,_,gas⟩ := simultaneous hp hq P
  refine ⟨k,x,hk,hx,eq,?_,?_,gas⟩
  · linarith only [hp,b,mul_pos (mul_pos (hk 8) (hk 1))
      (show 0 < 5*(P+Q) by linarith)]
  intro G Y _ hy limit
  have gt := lt_trans (show G < P by linarith only [hp,limit]) a
  refine ⟨gt,?_⟩
  rintro (⟨bad,_⟩|h)
  · exact (not_le.mpr gt) bad
  let ν := ceiling (k 2) (k 3) (k 4) (k 7)
  let K := k 9+k 10
  have o := hk 10
  have pk : 0 < K := add_pos (hk 9) o
  have pv : 0 < ν := by
    have pos : 0 < ν/K := lt_trans (by linarith only [hp]) t
    exact (mul_pos pos pk).trans_eq (div_mul_cancel₀ _ pk.ne')
  have A := hk 0
  have h8 := hk 8
  change (ν+k 8*Y*((k 10+ν)/K))/k 0+max 0 ((k 10+ν)/K-1) ≤ G at h
  have le : (k 10+ν)/K-1 ≤ G :=
    (le_max_right _ _).trans ((le_add_of_nonneg_left (by positivity)).trans h)
  have up : ν/K ≤ (k 10+ν)/K := div_le_div_of_nonneg_right
    (le_add_of_nonneg_left o.le) pk.le
  change P < ν/K at t
  linarith only [hp,t,up,le,limit]

#print axioms separation
end
end GlobalEnvZ.Residence
