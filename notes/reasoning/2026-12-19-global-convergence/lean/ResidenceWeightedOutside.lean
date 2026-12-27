import ResidenceWeightedFamily
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

variable {P Q u v : ℝ}

theorem high_supply {C F J : ℝ} (hp : 13 ≤ P) (hc : C = (F+2)*5/6)
    (hf : 4*P ≤ F) (hj : 5*P ≤ J) :
    3*P ≤ C*F/(1+F) ∧ P ≤ ceiling C 1 F J := by
  have f : 0 < F := by linarith
  have c : 0 < C := by linarith
  have j : 0 < J := by linarith
  have a : 3*P ≤ C*F/(1+F) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hf f.le,congrArg (fun x => x*F) hc,hf,hp,
      sq_nonneg F]
  refine ⟨a,?_⟩
  have b := (le_div_iff₀ (by positivity : 0 < 1+F)).mp a
  rw [ceiling,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right b j.le,
    mul_le_mul_of_nonneg_right hf (mul_pos c j).le,
    mul_le_mul_of_nonneg_right hj (mul_pos c f).le,mul_pos (mul_pos c f) j]

theorem weighted_family (hp : 13 ≤ P) (hq : 13 ≤ Q) (hu : 0 < u)
    (hb : 100*P*u ≤ v) (hv : v ≤ 1) :
    let k := weightedRates P Q u v
    k 1 ≤ v ∧ k 9+k 10 = v ∧ 1/(20*u) ≤ Sensor.ratio k ∧
      P ≤ ceiling (k 2) (k 3) (k 4) (k 7) ∧
      Cut.ClassGlobal k 1 1 (P+Q) := by
  intro k
  obtain ⟨hk,hx,tx,eq⟩ := weighted_balances hp hq hu hb hv
  obtain ⟨vp,us,j,f,c,b⟩ := small_limits hp hu hb hv
  have p : 0 < P := by linarith
  have ex : k 9+k 10 = v := by norm_num [k,weightedRates]
  have bl : k 1 ≤ 60*P*u := b
  have bv : k 1 ≤ v := by linarith only [bl,hb,mul_pos p hu]
  obtain ⟨a,ν⟩ := high_supply (C := k 2) (F := k 4) (J := k 7) hp rfl f
    (show 5*P ≤ 5*smallFlux P u v by linarith only [j])
  refine ⟨bv,ex,?_,ν,?_⟩
  · have f0 : 0 < k 4 := hk 4
    have b0 : 0 < k 1 := hk 1
    change 1/(20*u) ≤ k 2*k 4/(k 1*(1+k 4))
    rw [show k 2*k 4/(k 1*(1+k 4)) = (k 2*k 4/(1+k 4))/k 1 by field_simp,le_div_iff₀ b0]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [bl,mul_le_mul_of_nonneg_right a hu.le]
  apply weighted_release hk zero_le_one zero_lt_one hx tx eq
  · rw [mul_one,add_sub_cancel_left]; exact le_min hp hq
  · have h : k 8*P ≤ 1.1*(v+1) := by
      change (1+v)/(P-u)*P ≤ _
      rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
      linarith only [mul_le_mul_of_nonneg_left
        (show P ≤ 1.1*(P-u) by linarith) (by linarith : 0 ≤ 1+v)]
    have bound : productive k ≤ 3.6*P := (productive_bound hk).2.trans c
    change 2*productive k*(k 9+k 10+1+k 8*P) ≤ 16*P*(k 9+k 10+1)
    rw [ex]
    have h8 : 0 < k 8 := hk 8
    linarith only [mul_le_mul_of_nonneg_right bound (show 0 ≤ v+1+k 8*P by positivity),
      mul_le_mul_of_nonneg_left h p.le,mul_pos p (show 0 < v+1 by positivity)]
  change k 1*(k 8*P) ≤ (k 9+k 10)*(k 9+k 10+1+k 8*P)
  rw [ex]
  have h8 : 0 < k 8 := hk 8
  exact mul_le_mul bv (by linarith) (by positivity) vp.le

#print axioms high_supply
#print axioms weighted_family
end
end GlobalEnvZ.Residence
