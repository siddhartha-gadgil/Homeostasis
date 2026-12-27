import NineRates

/-! Physical rate bounds allowing near-certain catalytic transfer. -/
namespace GlobalEnvZ.Success
open Nine
noncomputable section

variable {A B C D F U J K O : ℝ}

structure Order (A B C D F U J K O : ℝ) : Prop where
  c : 0 < C
  f : 0 < F
  j : 0 < J
  ok : O < K
  fast : 5*K ≤ B
  off : 5*K/2 ≤ D
  slow : C ≤ K/2
  transfer : F ≤ O
  supply : O+J ≤ A
  release : A ≤ B
  jo : J ≤ O
  jk : J ≤ K/4
  reserve : J + cap A B C D F K O ≤ K-O
  escape : F*K/D ≤ U

structure Test (A B C D F U J K O d g s δ : ℝ) : Prop where
  supply : O+J ≤ A
  jd : O+J ≤ D
  jo : J ≤ O
  transfer : F ≤ O
  reserve : J + cap A B C D F K O ≤ K-O
  flux : C*F ≤ B*O
  width : 0 < d ∧ d < 1
  delivered : F*d ≤ U
  inward : K ≤ B*(1-d)
  corner : (1-d)*max (C/d) (cap A B C D F K O) ≤ D+F-K
  gp : 0 < g
  sp : 0 < s
  small : g+s < 1
  bind : B*g ≤ K
  cost : 2*(g+D/(D+F)*s) ≤ O/K
  free : (1+δ)*J+(D-J)*s ≤ (B+C+(1+δ)*J-K)*g
  atp : C*g ≤ (D+F-K)*s
  dp : 0 < δ
  cancel : δ*D = F
  lower : δ*C ≤ U-δ*J
  source : (1+δ)*J ≤ A

theorem Order.test (h : Order A B C D F U J K O) :
    Test A B C D F U J K O (K/D) ((1+F/D)*J/(B-4*K/3))
      (C*((1+F/D)*J/(B-4*K/3))/(D+F-K)) (F/D) := by
  have ho := h.j.trans_le h.jo
  have hk := ho.trans h.ok
  have hb : 0 < B := by linarith [h.fast]
  have hd : 0 < D := by linarith [h.off]
  have hf := h.f
  have hc := h.c
  have hj := h.j
  have hden : 0 < B-4*K/3 := by linarith [h.fast]
  have ht : 0 < D+F-K := by linarith [h.off]
  let δ := F/D
  let g := (1+δ)*J/(B-4*K/3)
  let s := C*g/(D+F-K)
  have hp : 0 < δ := div_pos hf hd
  have hg : 0 < g := div_pos (by positivity) hden
  have hs : 0 < s := div_pos (mul_pos hc hg) ht
  have eg : (B-4*K/3)*g = (1+δ)*J := mul_div_cancel₀ _ hden.ne'
  have es : (D+F-K)*s = C*g := mul_div_cancel₀ _ ht.ne'
  have sg : s ≤ g/3 := by
    have hw : C ≤ (D+F-K)/3 := by linarith [h.off,h.slow]
    apply le_of_mul_le_mul_left _ ht
    linarith only [es,mul_le_mul_of_nonneg_right hw hg.le]
  have ed : δ*D = F := div_mul_cancel₀ _ hd.ne'
  have dj : δ*J ≤ O/10 := by
    linarith only [ed,h.transfer,mul_le_mul_of_nonneg_left
      (show 10*J ≤ D by linarith [h.off,h.jk]) hp.le]
  have kg : K*g ≤ 3*O/10 := by
    linarith only [eg,dj,h.jo,mul_le_mul_of_nonneg_right h.fast hg.le]
  have cg : g ≤ 3/10*(O/K) := by field_simp; linarith only [kg]
  have oc : O/K < 1 := (div_lt_one hk).mpr h.ok
  have wd : K/D ≤ 2/5 := (div_le_iff₀ hd).mpr (by linarith [h.off])
  have du : δ*K ≤ U := by rw [show δ*K = F*K/D by unfold δ; ring]; exact h.escape
  refine ⟨h.supply,by linarith [h.jk,h.ok,h.off],h.jo,h.transfer,h.reserve,?_,
    ⟨div_pos hk hd,by linarith⟩,?_,?_,?_,hg,hs,?_,?_,?_,?_,es.ge,hp,ed,?_,?_⟩
  · exact mul_le_mul (by linarith [h.fast,h.slow]) h.transfer hf.le hb.le
  · rw [← mul_div_assoc]; exact h.escape
  · linarith only [h.fast,hk,mul_le_mul_of_nonneg_left wd hb.le]
  · have he : max (C/(K/D)) (cap A B C D F K O) ≤ D/2 := by
      apply max_le
      · field_simp
        linarith only [h.slow]
      · linarith [h.reserve,h.off]
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 1-K/D by linarith),
      div_mul_cancel₀ K hd.ne',h.off,hf,hk]
  · change g+s < 1
    linarith only [sg,cg,oc]
  · change B*g ≤ K
    linarith only [eg,kg,dj,h.jk,h.ok,ho]
  · change 2*(g+D/(D+F)*s) ≤ O/K
    have hw : D/(D+F) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith only [cg,sg,mul_le_mul_of_nonneg_right hw hs.le,hg]
  · change (1+δ)*J+(D-J)*s ≤ (B+C+(1+δ)*J-K)*g
    linarith only [eg,es,mul_le_mul_of_nonneg_left sg hk.le,
      mul_pos hf hs,mul_pos hj hs,mul_pos (show 0 < (1+δ)*J by positivity) hg]
  · change δ*C ≤ U-δ*J
    linarith only [du,mul_le_mul_of_nonneg_left
      (show C+J ≤ K by linarith [h.slow,h.jk]) hp.le]
  · change (1+δ)*J ≤ A
    linarith only [dj,h.supply,ho]

#print axioms Order.test
end
end GlobalEnvZ.Success
