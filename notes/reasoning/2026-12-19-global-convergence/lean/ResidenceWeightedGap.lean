import ResidenceWeightedOutside
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

theorem weighted_gap {P Q u v G Y : ℝ} (hp : 13 ≤ P) (hq : 13 ≤ Q)
    (hu : 0 < u) (hb : 100*P*u ≤ v) (hv : v ≤ 1)
    (hg : 0 ≤ G) (hy : 0 ≤ Y) (pool : 4*(2+G) ≤ P) :
    G < Sensor.ratio (weightedRates P Q u v) ∧ ¬ twinTest (weightedRates P Q u v) G Y := by
  let k := weightedRates P Q u v
  obtain ⟨_,ex,comp,time,_⟩ := weighted_family hp hq hu hb hv
  have hk : ∀ i, 0 < k i := (weighted_balances hp hq hu hb hv).1
  have vp : 0 < v := ex ▸ add_pos (hk 9) (hk 10)
  have gt : G < Sensor.ratio k := by
    apply lt_of_lt_of_le _ comp
    rw [lt_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right pool hu.le,hb,hv,hu]
  refine ⟨gt,?_⟩
  let ν := ceiling (k 2) (k 3) (k 4) (k 7)
  have pv : 0 < ν := (show 0 < P by linarith).trans_le time
  have e : k 9+k 10 = v := ex
  change ¬ twinTest k G Y
  rintro (⟨bad,_⟩|h)
  · exact (not_le.mpr gt) bad
  change (ν+k 8*Y*((k 10+ν)/(k 9+k 10)))/k 0+max 0 ((k 10+ν)/(k 9+k 10)-1) ≤ G at h
  rw [e] at h
  have o := hk 10
  have a := hk 0
  have h8 := hk 8
  have le : (k 10+ν)/v-1 ≤ G :=
    (le_max_right _ _).trans ((le_add_of_nonneg_left (by positivity)).trans h)
  rw [sub_le_iff_le_add,div_le_iff₀ vp] at le
  have b : P ≤ ν := time
  linarith only [le,b,o,pool,hg,mul_le_mul_of_nonneg_left hv
    (show 0 ≤ G+1 by positivity)]

theorem weighted_unbounded {P Q : ℝ} (hp : 13 ≤ P) (hq : 13 ≤ Q) (L : ℝ) :
    ∃ k x, (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 (P+Q) x ∧ x 6+x 7 = P ∧
      L < Sensor.ratio k ∧ L < ceiling (k 2) (k 3) (k 4) (k 7)/(k 9+k 10) ∧
      Cut.ClassGlobal k 1 1 (P+Q) := by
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
  obtain ⟨hk,hx,_,eq⟩ := weighted_balances hp hq up e.le hv
  obtain ⟨_,ex,comp,time,gas⟩ := weighted_family hp hq up e.le hv
  refine ⟨_,_,hk,hx,eq,lt_of_lt_of_le ?_ comp,?_,gas⟩
  · rw [lt_div_iff₀ (by positivity)]
    by_cases h : L ≤ 0
    · linarith only [mul_nonpos_of_nonpos_of_nonneg h up.le]
    linarith only [low,congrArg (fun t => L*t) e,
      mul_le_mul_of_nonneg_right hp (mul_pos (lt_of_not_ge h) up).le]
  rw [ex,lt_div_iff₀ vp]
  exact lt_of_lt_of_le (by linarith only [low,hp] : L*v < P) time

#print axioms weighted_gap
#print axioms weighted_unbounded
end
end GlobalEnvZ.Residence
