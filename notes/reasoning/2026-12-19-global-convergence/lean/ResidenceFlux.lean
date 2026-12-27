import ResidenceIndependent
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section

theorem supply_floor (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    (hR : 35*E ≤ R) (hf : x 6+x 7 = f*R) (lo : 0.24 ≤ f)
    (M : ℝ) (hM : 0 < M) (hT : 1 ≤ M*delay k) : 8*m ≤ M := by
  have hr : 0 < R := by linarith
  have he : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun tx 0
  have a := hx.2 2
  have b := hx.2 3
  have c := hx.2 5
  have d := hx.2 6
  have e := hx.2 7
  norm_num [envz_field] at a b c d e
  have j : 8*m*E ≤ k 7*x 5 := by
    have h : 8*E ≤ x 6+x 7 := by linarith only [hf,hR,hE,mul_le_mul_of_nonneg_right lo hr.le]
    linarith only [d,e,mul_pos (hk 10) (hx.1 7),mul_le_mul_of_nonneg_left h hm]
  have t : 8*m*E ≤ k 4*x 2 := by
    linarith only [j,b,c,mul_nonneg hm (hx.1 3).le,mul_nonneg hm (hx.1 5).le]
  have z : (k 2+k 3+k 4)/(k 2*k 4)*(8*m*E) ≤ x 1+x 2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos (hk 2) (hk 4))]
    linarith only [mul_le_mul_of_nonneg_left t (add_pos (add_pos (hk 2) (hk 3)) (hk 4)).le,
      congrArg (fun y => k 4*y) a,mul_nonneg hm (mul_pos (hk 4) (hx.1 2)).le]
  have u : 1/k 7*(8*m*E) ≤ x 5 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (hk 7)]
    linarith only [j]
  have w : delay k*(8*m*E) ≤ E := by
    unfold delay
    linarith only [z,u,he,hx.1 0,hx.1 3,hx.1 7]
  apply le_of_mul_le_mul_right _ hE
  linarith only [mul_le_mul_of_nonneg_left w hM.le,
    mul_le_mul_of_nonneg_right hT (show 0 ≤ 8*m*E by positivity)]

theorem flux_budget {A K O m M a h H : ℝ}
    (pa : 0 < a) (ph : 0 < h) (po : 0 < O) (pM : 0 < M)
    (exit : M ≤ K) (ok : O ≤ K) (growth : 8*m ≤ M)
    (bound : M*(a+h)+O*h ≤ A*a) (bal : H*a = (K+m)*h) :
    H*O/(A*K) ≤ 1 ∧ H*O/(A*K)+M*((K+H)/(A*K))+max 0 ((O+M)/K-1) ≤ 2.125 := by
  have pk := pM.trans_le exit
  have pA : 0 < A := pos_of_mul_pos_left ((by positivity : 0 < M*(a+h)+O*h).trans_le bound) pa.le
  have q : m*O ≤ M*K := mul_le_mul (by linarith : m ≤ M) ok po.le pM.le
  constructor
  · rw [div_le_one (mul_pos pA pk)]
    apply le_of_mul_le_mul_right _ pa
    linarith only [mul_le_mul_of_nonneg_left bound pk.le,
      congrArg (fun x => x*O) bal,mul_le_mul_of_nonneg_right q ph.le,mul_pos pk (mul_pos pM pa)]
  have extra : max 0 ((O+M)/K-1) ≤ 1 := by
    apply max_le zero_le_one
    rw [sub_le_iff_le_add,div_le_iff₀ pk]
    linarith only [ok,exit]
  have u : H*O/(A*K)+M*((K+H)/(A*K)) ≤ 1.125 := by
    rw [← mul_div_assoc,← add_div,div_le_iff₀ (mul_pos pA pk)]
    apply le_of_mul_le_mul_right _ pa
    have t : 8*m ≤ K := growth.trans exit
    linarith only [mul_le_mul_of_nonneg_left bound pk.le,congrArg (fun x => x*(O+M)) bal,
      mul_le_mul_of_nonneg_right t (mul_pos (add_pos po pM) ph).le,mul_pos pk (mul_pos pM pa)]
  linarith only [u,extra]

#print axioms supply_floor
#print axioms flux_budget
end
end GlobalEnvZ.Residence
