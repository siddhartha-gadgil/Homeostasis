import ChemicalLoss

namespace GlobalEnvZ.Chemical
open Nine LeanTheory.CRN.Design
noncomputable section

private theorem normalized {j : ℝ} (hu : j ≤ 1/4) :
    (1-j)*((j+1/2)/3)*(1+2*(1-j)/5) ≤ 1/4 := by
  linarith only [sq_nonneg (1-5*j),sq_nonneg j,mul_le_mul_of_nonneg_right hu (sq_nonneg j)]

theorem scalar_bound {C D F J K O : ℝ} (hc : 0 < C) (hf : 0 < F) (hj : 0 < J)
    (hjo : J ≤ O) (hjk : J ≤ K/4) (hK : O+J ≤ K)
    (hf' : F ≤ O) (hd : 5*K/2 ≤ D) (hc' : C ≤ K/2) :
    floorRate C D F J K O * (1+F/D) ≤ (J+O)/4 := by
  have ho := hj.trans_le hjo
  have hk : 0 < K := by linarith
  have dp : 0 < D := by linarith
  have hfd : F/D ≤ 2*O/(5*K) := by
    rw [div_le_div_iff₀ dp (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hf' hk.le,mul_le_mul_of_nonneg_left hd ho.le]
  have pp : 0 < 1+F/D := by positivity
  unfold floorRate
  rw [max_mul_of_nonneg _ _ pp.le]
  apply max_le
  · let j := J/K
    have jp : 0 ≤ j := (div_pos hj hk).le
    have ju : j ≤ 1/4 := (div_le_iff₀ hk).mpr (by linarith)
    have jk : j*K = J := div_mul_cancel₀ _ hk.ne'
    have jo : O ≤ (J+O)*(1-j) := by
      linarith only [mul_le_mul_of_nonneg_left hK jp,jk]
    have da : 1+F/D ≤ 1+2*(1-j)/5 := by
      have b : O/K ≤ 1-j := (div_le_iff₀ hk).mpr (by linarith only [jk,hK])
      rw [show 2*O/(5*K) = 2*(O/K)/5 by ring] at hfd
      linarith
    have rat : (J+C)/(D+C) ≤ (j+1/2)/3 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [jk,mul_le_mul_of_nonneg_left hd jp,hd,hc',
        mul_le_mul_of_nonneg_right hc' (show 0 ≤ 5/2-j by linarith)]
    have b : F*(J+C)/(D+C) ≤ (J+O)*(1-j)*((j+1/2)/3) := by
      rw [mul_div_assoc]
      exact mul_le_mul (hf'.trans jo) rat (by positivity) (ho.le.trans jo)
    apply (mul_le_mul b da pp.le (mul_nonneg (ho.le.trans jo) (by positivity))).trans
    linarith only [mul_le_mul_of_nonneg_left (normalized ju) (add_pos hj ho).le]
  · have b : J*F*K/(D*O) ≤ 2*J/5 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hf' (mul_pos hj hk).le,
        mul_le_mul_of_nonneg_right hd (mul_pos hj ho).le]
    apply (mul_le_mul b (add_le_add le_rfl hfd) pp.le (by positivity)).trans
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hjk ho.le,
      mul_le_mul_of_nonneg_right hjo hk.le,mul_pos ho hk]

variable {k : Nine.Rates} {E R m M : ℝ}

theorem cutoff_le (h : Order k) : cutoff k ≤ (k 7+k 10)/4 := by
  have hp := h.pos
  have hn : 0 < Lmax k := by
    unfold Lmax cap K
    have := hp 0
    have := hp 1
    have := hp 2
    have := hp 3
    have := hp 4
    have := hp 9
    have := hp 10
    positivity
  have hs : k 10+k 7 ≤ K k := by unfold K; linarith [h.reserve]
  have b := scalar_bound (hp 2) (hp 4) (hp 7) (le_min_iff.mp h.catalytic).1
    (le_min_iff.mp h.catalytic).2 hs h.transfer h.off h.slow
  unfold cutoff
  rw [max_mul_of_nonneg _ _ (zero_le_one.trans (amp_ge hp)),zero_mul]
  exact max_le ((mul_le_mul_of_nonneg_right (sub_le_self (V k) (hp 6).le)
    (zero_le_one.trans (amp_ge hp))).trans b) (by linarith [hp 7,hp 10])

theorem sufficient_mono (hp : ∀ i, 0 < k i) (hr : 0 < R) (hm : 0 ≤ m) (hu : m ≤ M) :
    sufficient k m R ≤ sufficient k M R := by
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have h4 := hp 4
  have h5 := hp 5
  have ht : residence k m ≤ residence k M := by
    unfold residence
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hu) (by positivity)) (by positivity))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul ht (add_le_add le_rfl hu) (by positivity) (residence_pos hp (hm.trans hu)).le))
    (div_nonneg (le_max_right _ _) h5.le))

/-- A single total-concentration check at the new cutoff works at every growth rate. -/
theorem all_growth (h : Order k) (he : 0 < E) (hr : 0 < R)
    (hc : cutoff k ≤ M) (hb : sufficient k M R ≤ E)
    (hm : 0 ≤ m) (hy : m = 0 → Growth.Y k < R) :
    ∃ x, Growth.PositiveSteady k m E R x ∧ envzCons x = ![E,R] ∧ Stable k m E R x := by
  rcases le_or_gt m M with hu|hu
  · exact totals h hm he hr hy (.inl ((sufficient_mono h.pos hr hm hu).trans hb))
  · have hp : 0 ≤ cutoff k := mul_nonneg (le_max_right _ _) (zero_le_one.trans (amp_ge h.pos))
    exact beyond_cutoff h he hr ((hp.trans hc).trans_lt hu) (hc.trans hu.le)

#print axioms cutoff_le
#print axioms all_growth
end
end GlobalEnvZ.Chemical
