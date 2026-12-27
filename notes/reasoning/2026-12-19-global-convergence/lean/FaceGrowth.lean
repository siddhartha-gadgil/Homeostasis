import FaceShift
namespace GlobalEnvZ.Priced.Face
open Nine LeanTheory.CRN.Design
open Equal (rates)
noncomputable section

variable {b I J l E R m : ℝ} {x : Species}

set_option maxHeartbeats 1200000 in
theorem loss_bound (hi : 0 < I) (hm : 1/54 ≤ m)
    (hx : Growth.PositiveSteady (rates b I J l) m E R x)
    (hj : J ≤ 1/4) (hg : b*x 4 ≤ 1/4) : l*x 6 ≤ 7/8 := by
  have e0 := hx.2 0
  have e2 := hx.2 2
  have e3 := hx.2 3
  have e5 := hx.2 5
  have e6 := hx.2 6
  have e7 := hx.2 7
  norm_num [rates,envz_field] at e0 e2 e3 e5 e6 e7
  have mp : 0 < m := by linarith
  have a := hx.1 0
  have c := hx.1 5
  have h := hx.1 7
  have p : 4*(J+m)*x 5 ≤ x 3 := by
    linarith only [e5,mul_pos hi c,mul_le_mul_of_nonneg_right hg (hx.1 3).le]
  have d : (1+4*m)*(1+m)*x 7 ≤ (J+m)*x 5 := by
    have v : (1+m)*x 7 ≤ J*x 5 := by linarith only [e6,e7,mul_pos mp (hx.1 6)]
    linarith only [mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ 1+4*m),
      mul_le_mul_of_nonneg_right hj (mul_pos mp c).le]
  have t : (1+4*m)^2*(1+m)*x 7 ≤ x 2 := by
    linarith only [e3,e5,mul_le_mul_of_nonneg_left p mp.le,
      mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ 1+4*m)]
  have z : (1+4*m)^2*(1+m)*(2+m)*x 7 ≤ (1+m)*x 0 + m*x 7 := by
    linarith only [e0,e2,e7,mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 2+m)]
  have co : 8/7 + m/2 ≤ (1+4*m)^2 := by nlinarith [sq_nonneg (m-1/54)]
  apply le_of_mul_le_mul_right _ (show 0 < (1+m)*x 0 by positivity)
  linarith only [z,mul_le_mul_of_nonneg_right co (by positivity : 0 ≤ (1+m)*(2+m)*x 7),
    congrArg (fun q => (1+m)*q) e7,show 0 < m^2*x 7 by positivity,
    show 0 < m^3*x 7 by positivity]

theorem growth_global (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 1/54 ≤ m) (he : 0 < E) (hr : 0 < R) (exit : 1/50 ≤ m+I+J) :
    ∃ x, Growth.PositiveSteady (rates b I J l) m E R x ∧ envzCons x = ![E,R] ∧
      Chemical.Stable (rates b I J l) m E R x := by
  have mp : 0 < m := by linarith
  rcases le_total (1/4) J with fast|slow
  · exact quarter_exit hb hi hj hl mp.le he hr (fun h => (mp.ne' h).elim)
      (le_max_of_le_left (by linarith))
  have hp := Equal.pos hb hi hj hl
  obtain ⟨y,hy⟩ := Growth.equilibrium_exists hp mp he hr
  have ty := Critical.equilibrium_totals mp y hy.2
  refine ⟨y,hy,ty,?_⟩
  rcases le_total J (3/100) with small|large
  · exact slow_growth_exit hb hi hj hl mp he hr hy ty small exit
  have bound : J ≤ 1 := by linarith
  rcases le_total (1/4) (b*y 4) with high|low
  · have h := sufficient (by norm_num : (1:ℝ) ≤ 4) (quarter _) hb hi hj hl mp.le hy bound
      ((mul_nonpos_of_nonneg_of_nonpos (le_max_left _ _) (sub_nonpos.mpr high)).trans hi.le)
    exact h.stable mp.le he hr hy ty
  apply (slow_window hb hi hj hl mp.le he hr hy ty bound
    (.inl (loss_bound hi hm hy slow low)) ?_).1
  rw [max_eq_left (by linarith : 1-50*J ≤ 0),zero_mul]
  exact hi.le

theorem one_fiftieth (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 1/50 ≤ m) (he : 0 < E) (hr : 0 < R) :
    ∃ x, Growth.PositiveSteady (rates b I J l) m E R x ∧ envzCons x = ![E,R] ∧
      Chemical.Stable (rates b I J l) m E R x :=
  growth_global hb hi hj hl (by linarith) he hr (by linarith)

#print axioms growth_global
#print axioms one_fiftieth
#print axioms loss_bound
end
end GlobalEnvZ.Priced.Face
