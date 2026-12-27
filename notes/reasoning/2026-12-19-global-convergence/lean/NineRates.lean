import LeanTheory.Design.EnvZFlow

/-! # Physical rate comparisons for the nine-ray norm -/

namespace GlobalEnvZ.Nine
noncomputable section

variable {A B C D F U J K O : ℝ}

/-- K is the sum of the two first-order removal-complex exit rates. -/
structure Order (A B C D F U J K O : ℝ) : Prop where
  a : 0 < A
  c : 0 < C
  f : 0 < F
  j : 0 < J
  ok : O < K
  fast : 4*K ≤ B
  off : 5*K/2 ≤ D
  slow : C ≤ K/2
  transfer : F ≤ 4*O
  release : A ≤ B
  uf : F ≤ U
  uo : O ≤ U
  ja : J ≤ A
  jo : J ≤ O
  jk : J ≤ K/2

def cap (A B C D F K O : ℝ) := A*C*F*K/(B*(D+F)*O)

structure Test (A B C D F U J K O d g s : ℝ) : Prop where
  ja : J ≤ A
  jd : J ≤ D
  jo : J ≤ O
  jk : J ≤ K/2
  uf : F ≤ U
  uo : O ≤ U
  flux : C*F ≤ B*O
  width : 0 < d ∧ d < 1
  delivered : F*d ≤ O
  inward : K ≤ B*(1-d)
  corner : (1-d)*max (C/d) (cap A B C D F K O) ≤ D+F-K
  gp : 0 < g
  sp : 0 < s
  small : g+s < 1
  bind : B*g ≤ K
  cost : 2*(g+D/(D+F)*s) ≤ O/K
  free : J+(D-J)*s ≤ (B+C+J-K)*g
  atp : C*g ≤ (D+F-K)*s

theorem Order.test (h : Order A B C D F U J K O) :
    Test A B C D F U J K O (1/4) (J/(B-4*K/3))
      (C*(J/(B-4*K/3))/(D+F-K)) := by
  have ho := h.j.trans_le h.jo
  have hk := ho.trans h.ok
  have hb : 0 < B := by linarith [h.fast]
  have hd : 0 < D := by linarith [h.off]
  have hf := h.f
  have hc := h.c
  have hj := h.j
  have hden : 0 < B-4*K/3 := by linarith [h.fast]
  have ht : 0 < D+F-K := by linarith [h.off]
  let g := J/(B-4*K/3)
  let s := C*g/(D+F-K)
  have hg : 0 < g := div_pos hj hden
  have hs : 0 < s := div_pos (mul_pos hc hg) ht
  have eg : (B-4*K/3)*g = J := mul_div_cancel₀ _ hden.ne'
  have es : (D+F-K)*s = C*g := mul_div_cancel₀ _ ht.ne'
  have sg : s ≤ g/3 := by
    have hw : C ≤ (D+F-K)/3 := by linarith [h.off,h.slow]
    apply le_of_mul_le_mul_left _ ht
    linarith only [es,mul_le_mul_of_nonneg_right hw hg.le]
  have bg : B*g ≤ 3*J/2 := by
    linarith only [eg,mul_le_mul_of_nonneg_right h.fast hg.le]
  have kg : 4*K*g ≤ 3*J/2 := (mul_le_mul_of_nonneg_right h.fast hg.le).trans bg
  have cg : g ≤ 3/8*(O/K) := by
    field_simp
    linarith only [kg,h.jo]
  have oc : O/K < 1 := (div_lt_one hk).mpr h.ok
  have cf : C*F ≤ K/2*(4*O) := mul_le_mul h.slow h.transfer hf.le (by positivity)
  have cp : cap A B C D F K O ≤ 4*K/5 := by
    unfold cap
    rw [div_le_iff₀ (by positivity)]
    have he : C*F ≤ 4/5*(D+F)*O := by
      linarith only [cf,mul_le_mul_of_nonneg_right h.off ho.le,mul_pos hf ho]
    linarith only [mul_le_mul_of_nonneg_right h.release (show 0 ≤ C*F*K by positivity),
      mul_le_mul_of_nonneg_right he (show 0 ≤ B*K by positivity)]
  refine ⟨h.ja,by linarith [h.jk,h.off],h.jo,h.jk,h.uf,h.uo,?_,by norm_num,
    by linarith [h.transfer],by linarith [h.fast],?_,hg,hs,?_,?_,?_,?_,es.ge⟩
  · linarith only [cf,mul_le_mul_of_nonneg_right h.fast ho.le,mul_pos hk ho]
  · have he : max (C/(1/4)) (cap A B C D F K O) ≤ 2*K :=
      max_le (by linarith [h.slow]) (by linarith)
    linarith [h.off]
  · change g+s < 1
    linarith
  · exact bg.trans (by linarith [h.jk])
  · change 2*(g+D/(D+F)*s) ≤ O/K
    have hw : D/(D+F) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith only [cg,sg,mul_le_mul_of_nonneg_right hw hs.le]
  · change J+(D-J)*s ≤ (B+C+J-K)*g
    linarith only [eg,es,mul_le_mul_of_nonneg_left sg hk.le,
      mul_pos hf hs,mul_pos hj hs,mul_pos hj hg]

#print axioms Order.test
end
end GlobalEnvZ.Nine
