import ResidenceWeightedSimultaneous
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}
theorem simultaneous {P Q : ℝ} (hp : 13 ≤ P) (hq : 13 ≤ Q) (L : ℝ) :
    ∃ k x, (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 (P+Q) x ∧ x 6+x 7 = P ∧
      L < Sensor.ratio k ∧ L < ceiling (k 2) (k 3) (k 4) (k 7)/(k 9+k 10) ∧
      L < k 1*k 8 ∧ k 9+k 10 ≤ 1/(1+|L|) ∧ Cut.ClassGlobal k 1 1 (P+Q) := by
  let v := 1/(1+|L|)
  let u := v/(100*P)
  have p : 0 < P := by linarith
  have vp : 0 < v := by unfold v; positivity
  have hv : v ≤ 1 := (div_le_one (by positivity : 0 < 1+|L|)).mpr (by simp)
  have up : 0 < u := by unfold u; positivity
  have e : 100*P*u = v := mul_div_cancel₀ _ (by positivity : 0 < 100*P).ne'
  have low : L*v < 1 := by
    unfold v
    rw [mul_one_div,div_lt_one (by positivity)]
    linarith only [le_abs_self L]
  let k := weightedRates P Q u v
  let x := weightedState P Q u
  obtain ⟨hk,hx,tx,eq⟩ := weighted_balances hp hq up e.le hv
  obtain ⟨be,ex,comp,time,_⟩ := weighted_family hp hq up e.le hv
  obtain ⟨_,small,_,_,c,_⟩ := small_limits hp up e.le hv
  refine shift_witness (k := k) (x := x) hp hq hk hx tx eq ?_ be ex ?_ time low le_rfl ?_
  · change u ≤ 0.30
    linarith only [small]
  · apply lt_of_lt_of_le _ comp
    rw [lt_div_iff₀ (by positivity)]
    by_cases h : L ≤ 0
    · linarith only [mul_nonpos_of_nonpos_of_nonneg h up.le]
    linarith only [low,congrArg (fun t => L*t) e,
      mul_le_mul_of_nonneg_right hp (mul_pos (lt_of_not_ge h) up).le]
  · have h : k 8*P ≤ 1.1*(v+1) := by
      change (1+v)/(P-u)*P ≤ _
      rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith only [hp,small])]
      linarith only [mul_le_mul_of_nonneg_left
        (show P ≤ 1.1*(P-u) by linarith only [hp,small]) (by linarith : 0 ≤ 1+v)]
    have bound : productive k ≤ 3.6*P := (productive_bound hk).2.trans c
    change 2*productive k*(k 9+k 10+1+k 8*P) ≤ (k 1+1)*(k 9+k 10+1+k 8*P)+16*P*(k 9+k 10+1)
    have ke : k 9+k 10 = v := ex
    rw [ke]
    have h8 : 0 < k 8 := hk 8
    have h1 : 0 < k 1 := hk 1
    linarith only [mul_le_mul_of_nonneg_right bound (show 0 ≤ v+1+k 8*P by positivity),
      mul_le_mul_of_nonneg_left h p.le,mul_pos p (show 0 < v+1 by positivity),
      show 0 < (k 1+1)*(v+1+k 8*P) by positivity]

#print axioms simultaneous
end
end GlobalEnvZ.Residence
