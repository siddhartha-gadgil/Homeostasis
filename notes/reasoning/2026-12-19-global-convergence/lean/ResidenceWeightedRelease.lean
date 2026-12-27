import ResidenceWeightedRates
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

theorem productive_bound (hk : ∀ i, 0 < k i) :
    ceiling (k 2) (k 3) (k 4) (k 7) ≤ productive k ∧ productive k ≤ k 2 := by
  have c := hk 2
  have d := hk 3
  have f := hk 4
  have j := hk 7
  unfold ceiling productive
  constructor
  · field_simp
    linarith only [mul_pos j c,mul_pos c f]
  field_simp
  linarith

theorem weighted_thirteen (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    {P : ℝ} (hp : x 6+x 7 = P) (meas : 13*E ≤ min P (R-P))
    (ha : 2*productive k*(k 9+k 10+m+k 8*P) ≤ weightDen k m P)
    (hb : k 1*(k 8*P) ≤ (k 9+k 10)*(k 9+k 10+m+k 8*P)) :
    Cut.ClassGlobal k m E R := by
  have t : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun tx 0
  have u : x 4+x 5+x 6+x 7 = R := congrFun tx 1
  obtain ⟨y,r⟩ := le_min_iff.mp meas
  have s : 8*(1+(1/2:ℝ))*E ≤ min (x 4) (x 6) := by
    apply le_min <;> linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 5,hx.1 7]
  have hy : x 6 ≤ P := by linarith [hx.1 7]
  apply weighted_rates hk hm he hx tx (by norm_num) s hy (by linarith only [ha])
  have q : 0 < productive k := div_pos (mul_pos (hk 2) (hk 4)) (add_pos (hk 3) (hk 4))
  have p := mul_pos (hk 1) (mul_pos (hk 8) ((hx.1 6).trans_le hy))
  linarith only [mul_le_mul_of_nonneg_left (productive_bound hk).1 p.le,
    mul_pos p (hk 9),mul_le_mul_of_nonneg_left hb q.le,
    mul_le_mul_of_nonneg_left ha (add_pos (hk 9) (hk 10)).le]

theorem weighted_release (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    {P : ℝ} (hp : x 6+x 7 = P) (meas : 13*E ≤ min P (R-P))
    (ha : 2*productive k*(k 9+k 10+m+k 8*P) ≤ k 0*(k 9+k 10+m))
    (hb : k 1*(k 8*P) ≤ (k 9+k 10)*(k 9+k 10+m+k 8*P)) :
    Cut.ClassGlobal k m E R := by
  apply weighted_thirteen hk hm he hx tx hp meas _ hb
  have h := add_pos_of_pos_of_nonneg (add_pos (hk 9) (hk 10)) hm
  exact ha.trans (le_add_of_nonneg_left (mul_pos (add_pos_of_pos_of_nonneg (hk 1) hm)
    (add_pos h (mul_pos (hk 8) (by linarith [hx.1 6,hx.1 7])))).le)

#print axioms productive_bound
#print axioms weighted_thirteen
#print axioms weighted_release
end
end GlobalEnvZ.Residence
