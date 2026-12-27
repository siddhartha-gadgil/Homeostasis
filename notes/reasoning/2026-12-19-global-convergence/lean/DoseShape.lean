import LeanTheory.Design.EnvZOptimum

namespace LeanTheory.CRN.Design.Growth
noncomputable section

variable {k : Fin 11 → ℝ} {m E R y z : ℝ}

theorem weight_pos (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : 0 < y) (hd : 0 < D k m y) : 0 < weight k m y := by
  obtain ⟨_,_,_,_,_,hu,hv⟩ := coefficients hk hm
  have hf : 0 < f k m y := div_pos (mul_pos hm hy) hd
  unfold weight
  positivity

theorem inverse_dose (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : 0 < y) (hd : 0 < D k m y) (he : base k m y < E) :
    ∃ s, 0 < s ∧ E = enzyme k m y s := by
  have h := weight_pos hk hm hy hd
  refine ⟨weight k m y/(E-base k m y),div_pos h (sub_pos.mpr he),?_⟩
  rw [enzyme_split,div_div_cancel₀ h.ne']
  ring

theorem below_dose (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E)
    (h : Achieves k m E R z) (hy : 0 < y) (hz : y ≤ z) :
    0 < D k m y ∧ base k m y < E ∧
    ∃ s, 0 < s ∧ E = enzyme k m y s ∧ regulator k m y s ≤ R := by
  obtain ⟨h₁,h₂,t,ht,et,rt⟩ := (achieves_iff hk hm).mp h
  have a : base k m z < E := by
    rw [et,enzyme_split]
    exact lt_add_of_pos_right _ (div_pos (weight_pos hk hm h₁ h₂) ht)
  rcases hz.eq_or_lt with e|e
  · subst y
    exact ⟨h₂,a,t,ht,et,rt.ge⟩
  have d := segment hk hm h₂ ⟨hy.le,e.le⟩
  have b := (base_inc hk hm hy e h₂).1.trans a
  obtain ⟨s,hs,es⟩ := inverse_dose hk hm hy d b
  exact ⟨d,b,s,hs,es,(output_inc hk hm he hy e h₂ hs ht es et).le.trans rt.ge⟩

theorem cost_identity (A B C s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (cost A B C t-cost A B C s)*(s*t) = (t-s)*(B*s*t-A) := by
  unfold cost
  field_simp
  ring

theorem cost_middle {A B C s t u : ℝ} (hb : 0 < B) (hs : 0 < s) (hst : s < t)
    (htu : t < u) (left : cost A B C s ≤ R) (right : cost A B C u ≤ R) :
    cost A B C t < R := by
  have ht := hs.trans hst
  have hu := ht.trans htu
  by_contra! bad
  have l : 0 ≤ B*s*t-A := by
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hst)
    rw [← cost_identity A B C s t hs ht]
    exact mul_nonneg (sub_nonneg.mpr (left.trans bad)) (by positivity)
  have r : B*t*u-A ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr htu)
    rw [← cost_identity A B C t u ht hu]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (right.trans bad)) (by positivity)
  linarith only [l,r,mul_pos (mul_pos hb ht) (sub_pos.mpr (hst.trans htu))]

theorem ratio_order (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : 0 < y)
    (hd : 0 < D k m y) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : enzyme k m y t < enzyme k m y s) : s < t := by
  by_contra! e
  rcases e.eq_or_lt with rfl|e
  · exact lt_irrefl _ h
  exact (enzyme_anti hk hm hy hd ht e).not_ge h.le

/-- Strict quasiconcavity of free OmpR-P in the total EnvZ supply.
Any intermediate dose beats the weaker endpoint. -/
theorem dose_middle (hk : ∀ i, 0 < k i) (hm : 0 < m)
    {L U u v : ℝ} (hl : 0 < L) (le : L < E) (eu : E < U)
    (a : Achieves k m L R u) (b : Achieves k m U R v) (c : Achieves k m E R z)
    (hy : 0 < y) (h₁ : y ≤ u) (h₂ : y ≤ v) : y < z := by
  have he := hl.trans le
  obtain ⟨hd,bl,r,hr,er,cr⟩ := below_dose hk hm hl a hy h₁
  obtain ⟨_,_,s,hs,es,cs⟩ := below_dose hk hm (he.trans eu) b hy h₂
  obtain ⟨t,ht,et⟩ := inverse_dose hk hm hy hd (bl.trans le)
  have st := ratio_order hk hm hy hd hs ht (by rwa [← es,← et])
  have tr := ratio_order hk hm hy hd ht hr (by rwa [← et,← er])
  have e : regulator k m y t < R :=
    cost_middle (pos_coeff hk hm hy hd).2.1 hs st tr cs cr
  obtain ⟨hz,_,w,hw,ew,rw'⟩ := (achieves_iff hk hm).mp c
  by_contra! bad
  rcases bad.eq_or_lt with rfl|bad
  · have eq : t = w := by
      rw [enzyme_split] at et ew
      have p := weight_pos hk hm hy hd
      have q : weight k m z/t = weight k m z/w := by linarith
      rw [div_eq_div_iff ht.ne' hw.ne'] at q
      exact (mul_left_cancel₀ p.ne' q).symm
    exact e.ne (eq.symm ▸ rw'.symm)
  exact (output_inc hk hm he hz bad hd hw ht ew et).not_ge (e.le.trans rw'.le)

#print axioms dose_middle

/-- The two doses for a common target are reciprocal after subtracting
the output-dependent baseline. The product does not involve the regulator total. -/
theorem dose_product (hk : ∀ i, 0 < k i) (hm : 0 < m)
    {L U : ℝ} (h : L < U) (a : Achieves k m L R y) (b : Achieves k m U R y) :
    ca k m y * (L-base k m y) * (U-base k m y) = cb k m y * (weight k m y)^2 := by
  obtain ⟨hy,hd,t,ht,et,rt⟩ := (achieves_iff hk hm).mp a
  obtain ⟨_,_,s,hs,es,rs⟩ := (achieves_iff hk hm).mp b
  have lt := ratio_order hk hm hy hd hs ht (by rwa [← es,← et])
  have e := cost_identity (ca k m y) (cb k m y) (cc k m y) s t hs ht
  change (regulator k m y t - regulator k m y s) * _ = _ at e
  rw [← rt,← rs,sub_self,zero_mul] at e
  have r := sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left (sub_pos.mpr lt).ne')
  rw [et,es,enzyme_split,enzyme_split,add_sub_cancel_left,add_sub_cancel_left,← r]
  field_simp

/-- Every positive-rate equilibrium response is strictly increasing up
to its maximum and strictly decreasing thereafter. -/
theorem dose_shape (hk : ∀ i, 0 < k i) (hm : 0 < m) (hr : 0 < R)
    (f : ℝ → ℝ) (hf : ∀ E, 0 < E → Achieves k m E R (f E)) :
    ∃ M : ℝ, 0 < M ∧ StrictMonoOn f (Set.Ioc 0 M) ∧ StrictAntiOn f (Set.Ici M) := by
  obtain ⟨y,M,_,hM,ho,upper,uniq,_⟩ := optimum hk hm hr
  have eq : f M = y := by
    obtain ⟨x,hx,ex⟩ := hf M hM
    obtain ⟨z,hz,ez⟩ := ho
    rw [← ex,← ez,(unique_equilibrium hk hm hM hr).unique hx hz]
  have strict (x : ℝ) (hx : 0 < x) (ne : x ≠ M) : f x < y := by
    refine (upper _ _ (hf x hx)).lt_of_ne fun e => ne (uniq x ?_)
    rw [← e]
    exact hf x hx
  have pos (x) (hx : 0 < x) := ((achieves_iff hk hm).mp (hf x hx)).1
  refine ⟨M,hM,?_,?_⟩
  · intro a ha b hb hab
    have e := strict a ha.1 (hab.trans_le hb.2).ne
    rcases hb.2.eq_or_lt with rfl|lt
    · exact e.trans_eq eq.symm
    exact dose_middle hk hm ha.1 hab lt (hf a ha.1) ho (hf b hb.1) (pos a ha.1) le_rfl e.le
  intro a ha b hb hab
  have bp := hM.trans_le hb
  have e := strict b bp (lt_of_le_of_lt ha hab).ne'
  rcases (show M ≤ a from ha).eq_or_lt with rfl|lt
  · exact e.trans_eq eq.symm
  exact dose_middle hk hm hM lt hab ho (hf b bp) (hf a (hM.trans lt)) (pos b bp) e.le le_rfl

#print axioms dose_product
#print axioms dose_shape

end
end LeanTheory.CRN.Design.Growth
