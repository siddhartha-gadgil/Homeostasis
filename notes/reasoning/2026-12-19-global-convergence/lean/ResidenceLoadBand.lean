import ResidenceLoadShare
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R U : ℝ} {x : State}

theorem load_band (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E U x) (tx : envzCons x = ![E,U])
    (cap : R ≤ U) (ab : 35*E ≤ R) (lo : 0.24*R ≤ x 6+x 7) (hi : x 6+x 7 ≤ 0.30*R)
    (w B d g : ℝ) (hw : 0 < w) (hw' : w ≤ 1) (hb : 1 ≤ B) (hd : 0 ≤ d)
    (stock : 11.5+w ≤ B*(g-w)) (cost : g+4*(d/(1+d)) ≤ 2.4)
    (share : (x 6+x 7+E)*x 3 ≤ d*x 4*E)
    (exit : B*m ≤ k 9+k 10)
    (rel : k 10*x 7+11.5*m*(x 0+x 7) ≤ w*(k 0*x 0)) :
    Cut.ClassGlobal k m E U := by
  have hr : 0 < R := by linarith
  have ss : 0 < R/35 := by positivity
  have hs : E ≤ R/35 := by linarith
  have q : x 6+x 7+E ≤ 11.5*(R/35) := by linarith
  have hgw : 0 ≤ g-w := by
    by_contra! lt
    linarith only [stock,hw,mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ B) lt.le]
  refine load_global hk hm he hx tx cap ab lo hi (w*(R/35)/E) ?_ (by positivity)
    (by linarith only [exit,mul_le_mul_of_nonneg_right hb hm]) ?_ d g hd share ?_ cost
  · rw [div_mul_cancel₀ _ he.ne']
    exact mul_le_of_le_one_left ss.le hw'
  · unfold releaseLoad burden
    have e := mul_le_mul_of_nonneg_left rel ss.le
    have p := mul_le_mul_of_nonneg_right hs (mul_pos (hk 10) (hx.1 7)).le
    have v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q hm)
      (add_pos (hx.1 0) (hx.1 7)).le
    field_simp
    linarith only [e,p,v]
  rw [div_mul_cancel₀ _ he.ne']
  linarith only [mul_le_mul_of_nonneg_left q hm,
    mul_le_mul_of_nonneg_right stock (mul_nonneg hm ss.le),
    mul_le_mul_of_nonneg_right exit (mul_nonneg hgw ss.le)]

theorem load_rows (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E U x) (tx : envzCons x = ![E,U])
    (cap : R ≤ U) (ab : 35*E ≤ R) (lo : 0.24*R ≤ x 6+x 7) (hi : x 6+x 7 ≤ 0.30*R)
    (test : (21*m ≤ k 9+k 10 ∧ 2*k 10*x 7+23*m*(x 0+x 7) ≤ k 0*x 0) ∨
      (15*m ≤ k 9+k 10 ∧ 3*x 3 ≤ E ∧ k 10*x 7+11.5*m*(x 0+x 7) ≤ k 0*x 0)) :
    Cut.ClassGlobal k m E U := by
  have ht : x 4+x 5+x 6+x 7 = U := congrFun tx 1
  have t : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun tx 0
  have p : x 3 ≤ E := by linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 5,hx.1 7]
  have q : x 6+x 7+E ≤ 23/47*x 4 := by
    linarith only [ht,cap,ab,hi,t,hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 7]
  rcases test with ⟨exit,rel⟩|⟨exit,small,rel⟩
  · refine load_band hk hm he hx tx cap ab lo hi 0.5 21 (23/47) (15/14) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ exit
      (by linarith only [rel])
    exact mul_le_mul q p (hx.1 3).le (mul_nonneg (by norm_num) (hx.1 4).le)
  refine load_band hk hm he hx tx cap ab lo hi 1 15 (23/141) (11/6) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ exit
    (by linarith only [rel])
  linarith only [mul_le_mul_of_nonneg_right q (hx.1 3).le,mul_le_mul_of_nonneg_left small (hx.1 4).le]

#print axioms load_band
#print axioms load_rows
end
end GlobalEnvZ.Residence
