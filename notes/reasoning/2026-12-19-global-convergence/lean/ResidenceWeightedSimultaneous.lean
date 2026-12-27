import ResidenceWeightedShiftGlobal
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

theorem shift_witness {P Q v L : ℝ} (hp : 13 ≤ P) (hq : 13 ≤ Q)
    (hk : ∀ i, 0 < k i) (hx : Growth.PositiveSteady k 1 1 (P+Q) x)
    (tx : envzCons x = ![1,P+Q]) (eq : x 6+x 7 = P)
    (small : x 0 ≤ x 1) (be : k 1 ≤ v) (ex : k 9+k 10 = v)
    (comp : L < Sensor.ratio k) (time : P ≤ ceiling (k 2) (k 3) (k 4) (k 7))
    (low : L*v < 1) (hv : v ≤ 1/(1+|L|))
    (ha : 2*productive k*(k 9+k 10+1+k 8*P) ≤ weightDen k 1 P) :
    ∃ k x, (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 (P+Q) x ∧ x 6+x 7 = P ∧
      L < Sensor.ratio k ∧ L < ceiling (k 2) (k 3) (k 4) (k 7)/(k 9+k 10) ∧
      L < k 1*k 8 ∧ k 9+k 10 ≤ 1/(1+|L|) ∧ Cut.ClassGlobal k 1 1 (P+Q) := by
  have vp := (hk 1).trans_le be
  have p : 0 < P := by linarith only [hp]
  obtain ⟨s,ps,us,big⟩ := shift_fast hk hx L
  obtain ⟨hl,hy⟩ := shift_steady hk zero_le_one hx ps us
  obtain ⟨_,_,_,_,same,ν⟩ := shift_factors hk hx us
  have ex' : shiftRates k x 1 s 9+shiftRates k x 1 s 10 = v := ex
  have gas := shift_global hk zero_le_one zero_lt_one hx tx eq
    (by rw [mul_one,add_sub_cancel_left]; exact le_min hp hq) ha (be.trans_eq ex.symm) ps us
  refine ⟨shiftRates k x 1 s,shiftState x s,hl,hy,eq,comp.trans_eq same.symm,?_,big,
    ex'.le.trans hv,gas⟩
  have f : 1/2 ≤ x 1/freed x s := by
    have h : 0 < freed x s := add_pos_of_pos_of_nonneg (hx.1 1)
      (mul_nonneg (sub_nonneg.mpr us) (hx.1 0).le)
    rw [le_div_iff₀ h]
    unfold freed
    linarith only [small,mul_pos ps (hx.1 0)]
  rw [ex',lt_div_iff₀ vp]
  exact lt_of_lt_of_le (lt_of_lt_of_le (by linarith only [low,hp] : L*v < 1/2*P)
    (mul_le_mul f time p.le (by positivity))) ν

#print axioms shift_witness
end
end GlobalEnvZ.Residence
