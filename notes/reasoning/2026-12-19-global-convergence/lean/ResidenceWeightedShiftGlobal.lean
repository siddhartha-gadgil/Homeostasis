import ResidenceWeightedScale
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

theorem shift_global {P s : ℝ} (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    (hp : x 6+x 7 = P) (meas : 13*E ≤ min P (R-P))
    (ha : 2*productive k*(k 9+k 10+m+k 8*P) ≤ weightDen k m P)
    (hb : k 1 ≤ k 9+k 10) (hs : 0 < s) (hu : s ≤ 1) :
    Cut.ClassGlobal (shiftRates k x m s) m E R := by
  obtain ⟨hl,hy⟩ := shift_steady hk hm hx hs hu
  have ty : envzCons (shiftState x s) = ![E,R] := by
    ext i
    have h := congrFun tx i
    fin_cases i <;> norm_num [envzCons,shiftState,freed] at h ⊢ <;> linarith only [h]
  obtain ⟨p,r,b,c,_,_⟩ := shift_factors hk hx hu
  have pk := add_pos (hk 9) (hk 10)
  have H := mul_pos (hk 8) (show 0 < P by linarith [hx.1 6,hx.1 7])
  have test := shift_release pk (hk 0) (add_pos_of_pos_of_nonneg pk hm) H hm hs hu p r
    ha ((mul_le_of_le_one_left (hk 1).le r).trans hb)
  apply weighted_thirteen hl hm he hy ty (P := P) hp meas
  · unfold weightDen
    rw [b,c]
    change _*(k 9+k 10+m+k 8/s*P) ≤ _*(k 9+k 10+m+k 8/s*P)+_*(k 9+k 10+m)
    rw [div_mul_eq_mul_div (k 8) s P]
    exact test.1
  rw [b]
  change _*(k 8/s*P) ≤ (k 9+k 10)*(k 9+k 10+m+k 8/s*P)
  rw [div_mul_eq_mul_div (k 8) s P]
  exact test.2

theorem shift_fast (hk : ∀ i, 0 < k i) (hx : Growth.PositiveSteady k m E R x)
    (L : ℝ) : ∃ s, 0 < s ∧ s ≤ 1 ∧ L < shiftRates k x m s 1*shiftRates k x m s 8 := by
  let w := x 1/(x 1+x 0)*k 1*k 8
  have pw := mul_pos (mul_pos (div_pos (hx.1 1) (add_pos (hx.1 1) (hx.1 0))) (hk 1)) (hk 8)
  let s := min 1 (w/(1+|L|))
  have ps : 0 < s := lt_min one_pos (div_pos pw (by positivity))
  have us : s ≤ 1 := min_le_left _ _
  refine ⟨s,ps,us,?_⟩
  obtain ⟨_,_,b,_,_,_⟩ := shift_factors hk hx us
  have h : s*(1+|L|) ≤ w := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have e : freed x s ≤ x 1+x 0 := by
    unfold freed
    linarith only [mul_pos ps (hx.1 0)]
  have p : 0 < freed x s := add_pos_of_pos_of_nonneg (hx.1 1)
    (mul_nonneg (sub_nonneg.mpr us) (hx.1 0).le)
  have u : w ≤ x 1/freed x s*k 1*k 8 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (hx.1 1).le p e) (hk 1).le) (hk 8).le
  rw [b]
  change L < _*(k 8/s)
  rw [← mul_div_assoc,lt_div_iff₀ ps]
  linarith only [u,h,mul_le_mul_of_nonneg_left (le_abs_self L) ps.le,ps]

#print axioms shift_global
#print axioms shift_fast
end
end GlobalEnvZ.Residence
