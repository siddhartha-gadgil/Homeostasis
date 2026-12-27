import SuccessRates

namespace GlobalEnvZ.Regulator
open Nine
noncomputable section
variable {A B C D F U J K O I G : ℝ}

def delta (D F J : ℝ) := 2*F/(D+F-J)
def threshold (C D F J O : ℝ) := max O (2*J+C*delta D F J)

structure Test (A B C D F I J K O G d g s δ : ℝ) : Prop where
  old : Nine.Test A B C D F (I+G) J K O d g s
  small : g+s < 1
  dp : 0 < δ
  du : δ < 1
  cancel : δ*(D+F-J) = 2*F
  free : 2*J+D*s ≤ (B+C+2*J-K)*g
  supply : 2*J ≤ A
  jd : 2*J ≤ D
  capture : 2*J+C*δ ≤ G

theorem rates (h : Success.Order A B C D F U J K O)
    (hi : 0 < I) (hjo : J ≤ O/2) (hG : threshold C D F J O ≤ G) :
    Test A B C D F I J K O G (K/D) (2*J/(B-4*K/3))
      (C*(2*J/(B-4*K/3))/(D+F-K)) (delta D F J) := by
  have ho := h.j.trans_le h.jo
  have hk := ho.trans h.ok
  have hd : 0 < D := by linarith [h.off]
  have hf := h.f
  have hc := h.c
  have hj := h.j
  have hden : 0 < B-4*K/3 := by linarith [h.fast]
  have ht : 0 < D+F-K := by linarith [h.off]
  let g := 2*J/(B-4*K/3)
  let s := C*g/(D+F-K)
  have hg : 0 < g := div_pos (by positivity) hden
  have hs : 0 < s := div_pos (mul_pos hc hg) ht
  have eg : (B-4*K/3)*g = 2*J := mul_div_cancel₀ _ hden.ne'
  have es : (D+F-K)*s = C*g := mul_div_cancel₀ _ ht.ne'
  have sg : s ≤ g/3 := by
    have hw : C ≤ (D+F-K)/3 := by linarith [h.off,h.slow]
    apply le_of_mul_le_mul_left _ ht
    linarith only [es,mul_le_mul_of_nonneg_right hw hg.le]
  have kg : K*g ≤ 6*J/11 := by
    linarith only [eg,mul_le_mul_of_nonneg_right h.fast hg.le]
  have cg : g ≤ 3/11*(O/K) := by field_simp; linarith only [kg,hjo]
  have oc : O/K < 1 := (div_lt_one hk).mpr h.ok
  have sm : g+s < 1 := by linarith
  have bs : B*g ≤ K := by linarith only [eg,kg,h.jk,hj]
  have co : 2*(g+D/(D+F)*s) ≤ O/K := by
    have hw : D/(D+F) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith only [cg,sg,mul_le_mul_of_nonneg_right hw hs.le,hg]
  have fr : 2*J+D*s ≤ (B+C+2*J-K)*g := by
    linarith only [eg,es,mul_le_mul_of_nonneg_left sg hk.le,mul_pos hf hs,mul_pos hj hg]
  have jd : 2*J ≤ D := by linarith [h.jk,h.off]
  have supply : 2*J ≤ A := by linarith [h.supply]
  have dp : 0 < D+F-J := by linarith
  obtain ⟨go,gc⟩ := max_le_iff.mp hG
  refine ⟨?_,sm,div_pos (by positivity) dp,
    (div_lt_one dp).mpr (by linarith [h.transfer,h.ok,h.jk,h.off]),
    div_mul_cancel₀ _ dp.ne',fr,supply,jd,gc⟩
  refine ⟨by linarith,by linarith,h.jo,by linarith [h.jk],by linarith [h.transfer],
    by linarith,h.test.flux,h.test.width,?_,h.test.inward,h.test.corner,hg,hs,sm,bs,co,?_,es.ge⟩
  · exact (mul_le_of_le_one_right hf.le h.test.width.2.le).trans h.transfer
  · change J+(D-J)*s ≤ (B+C+J-K)*g
    linarith only [fr,mul_le_mul_of_nonneg_left sm.le hj.le,mul_pos hj hs]

#print axioms rates
end
end GlobalEnvZ.Regulator
