import ResidenceLoadBand
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

theorem load_absolute (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    (ab : 35*E ≤ R) (lo : 8.4*E ≤ x 6+x 7) (hi : x 6+x 7 ≤ 0.30*R)
    (test : (21*m ≤ k 9+k 10 ∧ 2*k 10*x 7+23*m*(x 0+x 7) ≤ k 0*x 0) ∨
      (15*m ≤ k 9+k 10 ∧ 3*x 3 ≤ E ∧ k 10*x 7+11.5*m*(x 0+x 7) ≤ k 0*x 0)) :
    Cut.ClassGlobal k m E R := by
  let V := max (35*E) (10*(x 6+x 7)/3)
  have cap : V ≤ R := max_le ab (by linarith)
  have low : 0.24*V ≤ x 6+x 7 := by
    unfold V
    rcases le_total (35*E) (10*(x 6+x 7)/3) with h|h
    · rw [max_eq_right h]; linarith
    rw [max_eq_left h]; linarith
  exact load_rows hk hm he hx tx cap (le_max_left _ _) low
    (by unfold V; linarith only [le_max_right (35*E) (10*(x 6+x 7)/3)]) test

theorem load_kinetic (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    (ab : 35*E ≤ R) (lo : 8.4*E ≤ x 6+x 7) (hi : x 6+x 7 ≤ 0.30*R)
    (exit : 21*m ≤ k 9+k 10) (rel : 23*m+3*k 8*(x 6+x 7) ≤ k 0) :
    Cut.ClassGlobal k m E R := by
  apply load_absolute hk hm he hx tx ab lo hi
  left
  refine ⟨exit,?_⟩
  have h := hx.2 7
  norm_num [envz_field] at h
  linarith only [h,mul_le_mul_of_nonneg_right exit (hx.1 7).le,
    mul_le_mul_of_nonneg_right rel (hx.1 0).le,
    mul_pos (mul_pos (hk 8) (hx.1 0)) (hx.1 7),mul_pos (hk 9) (hx.1 7),
    mul_nonneg hm (hx.1 7).le]

theorem load_abundance (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    (ab : 70*E ≤ R) (lo : 16.8*E ≤ x 6+x 7) (hi : x 6+x 7 ≤ 0.30*R)
    (exit : 20*m ≤ k 9+k 10)
    (rel : k 10*x 7+22*m*(x 0+x 7) ≤ k 0*x 0) : Cut.ClassGlobal k m E R := by
  let V := max (70*E) (10*(x 6+x 7)/3)
  have cap : V ≤ R := max_le ab (by linarith)
  have low : 0.24*V ≤ x 6+x 7 := by
    unfold V
    rcases le_total (70*E) (10*(x 6+x 7)/3) with h|h
    · rw [max_eq_right h]; linarith
    rw [max_eq_left h]; linarith
  have high : x 6+x 7 ≤ 0.30*V := by
    unfold V
    linarith only [le_max_right (70*E) (10*(x 6+x 7)/3)]
  have hv : 70*E ≤ V := le_max_left _ _
  have hr : 0 < V := by linarith
  have hs : E ≤ V/70 := by linarith
  have ht : x 4+x 5+x 6+x 7 = R := congrFun tx 1
  have t : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun tx 0
  have p : x 3 ≤ E := by linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 5,hx.1 7]
  have q : x 6+x 7+E ≤ 22/48*x 4 := by
    linarith only [ht,ab,hi,t,hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 7]
  have b : x 6+x 7+E ≤ 22*(V/70) := by linarith
  refine load_global hk hm he hx tx cap (by linarith) low high (V/70/E) ?_ (by positivity)
    (by linarith) ?_ (22/48) 1.075 (by norm_num)
    (mul_le_mul q p (hx.1 3).le (mul_nonneg (by norm_num) (hx.1 4).le)) ?_ (by norm_num)
  · rw [div_mul_cancel₀ _ he.ne']; linarith
  · unfold releaseLoad burden
    have e := mul_le_mul_of_nonneg_left rel (he.trans_le hs).le
    have v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b hm)
      (add_pos (hx.1 0) (hx.1 7)).le
    field_simp
    linarith only [e,v,mul_le_mul_of_nonneg_right hs (mul_pos (hk 10) (hx.1 7)).le]
  rw [div_mul_cancel₀ _ he.ne']
  linarith only [mul_le_mul_of_nonneg_left b hm,mul_le_mul_of_nonneg_right exit hr.le]

#print axioms load_absolute
#print axioms load_kinetic
#print axioms load_abundance
end
end GlobalEnvZ.Residence
