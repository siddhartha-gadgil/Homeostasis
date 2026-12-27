import AreaSupply
namespace GlobalEnvZ.Area
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
open Priced.Equal (rates)
noncomputable section

variable {b I J l m E R : ℝ} {S : Set Species}


variable {Y : ℝ}

set_option maxHeartbeats 1200000 in
def Support.normalized (h : Support (rates b I J l) m E R S)
    (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 0 < m) (he : 0 < E) (slow : J ≤ 1/50)
    (peak : ∀ x ∈ S, l*x 6 ≤ Y) : Chain S Y where
  a x := x.val 0 / feed J m E x.val
  z x := x.val 1 / feed J m E x.val
  t x := x.val 2 / feed J m E x.val
  h x := x.val 7 / feed J m E x.val
  y x := (x.val 6 - 1/l) / feed J m E x.val
  L x := l*x.val 6
  s x := m + logRate b I J m E x.val
  w x := (J*x.val 5 - m*(1/l)) / feed J m E x.val
  nn := by
    intro x
    have p := (h.feed_pos hj hm he x.property).le
    have n : ∀ i, 0 ≤ x.val i := h.nn _ x.property
    exact ⟨div_nonneg (n 0) p,div_nonneg (n 1) p,div_nonneg (n 2) p,div_nonneg (n 7) p⟩
  output x := ⟨mul_nonneg hl.le (h.nn _ x.property 6),peak _ x.property⟩
  source := by
    intro x
    rw [div_le_iff₀ (h.feed_pos hj hm he x.property)]
    unfold feed
    linarith [mul_pos hm he,mul_pos hm (one_div_pos.mpr hl)]
  lower x := by linarith [h.rate_lower hb hi hj hm he _ x.property]
  shifted := by
    intro x
    have p := h.feed_pos hj hm he x.property
    have e := (lt_div_iff₀' hl).mpr (h.shifted hl hm he.le _ x.property)
    unfold excess at e
    have eq := mul_lt_mul_of_pos_right e hl
    rw [div_mul_cancel₀ _ hl.ne'] at eq
    field_simp
    linarith only [eq]
  sign := by
    intro x hx
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((lt_div_iff₀' hl).mpr hx).le)
      (h.feed_pos hj hm he x.property).le
  maximum := by
    intro A Z T H B
    let f := fun x : Species => A*x 0+Z*x 1+T*x 2+H*x 7+B*(x 6-1/l)
    let g := fun x : Species =>
      let v := velocity (rates b I J l) m E R x
      A*v 0+Z*v 1+T*v 2+H*v 7+B*v 6
    have df (z : ℝ → Species) (x : Species) (_ : z 0 = x)
        (dz : HasDerivAt z (velocity (rates b I J l) m E R x) 0) :
        HasDerivAt (fun t => f (z t)) (g x) 0 := by
      have d := hasDerivAt_pi.mp dz
      exact (((((d 0).const_mul A).add ((d 1).const_mul Z)).add
        ((d 2).const_mul T)).add ((d 7).const_mul H)).add (((d 6).sub_const (1/l)).const_mul B)
    obtain ⟨x,hx,mx,dx⟩ := h.ratio_max hj hm he f g (by unfold f; fun_prop) df
    refine ⟨⟨x,hx⟩,?_,?_⟩
    · intro y
      simpa only [f,add_div,mul_div_assoc] using mx y.val y.property
    have p := h.feed_pos hj hm he hx
    simp only [g,f,velocity,envz_field] at dx
    norm_num [rates] at dx
    dsimp only
    simp only [← one_div] at dx
    generalize 1/l = w at *
    field_simp
    unfold feed
    linear_combination -dx

theorem Support.growth_bound (h : Support (rates b I J l) m E R S)
    (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 0 < m) (he : 0 < E) (slow : J ≤ 1/50)
    (large : 2/17 < l*((m+J)*E))
    (hy : 2 ≤ Y) (peak : ∀ x ∈ S, l*x 6 ≤ Y) :
    ∀ x ∈ S, m+logRate b I J m E x ≤ discount Y m := by
  let c := h.normalized hb hi hj hl hm he slow peak
  have sign (i : S) (e : 1 ≤ c.L i) : 0 ≤ c.y i :=
    div_nonneg (sub_nonneg.mpr ((div_le_iff₀' hl).mpr e)) (h.feed_pos hj hm he i.property).le
  obtain ⟨H,lo,hiH,hyH,env⟩ := c.envelope sign hy
  have base : (H+0.17)/50 ≤ min (Y/25-1/50) (3/10) :=
    le_min (by linarith) (by linarith)
  let C := min (Y/25-1/50) (3/10) + m
  have pos : 0 ≤ C := by unfold C; linarith
  have ht (x) (hx : x ∈ S) : J*x 2 ≤ C*feed J m E x := by
    have f := h.feed_pos hj hm he hx
    have a : x 2 / feed J m E x ≤ H := (env ⟨x,hx⟩).2.1
    have jH : J*H ≤ C := by
      unfold C
      linarith [mul_le_mul_of_nonneg_right slow (by linarith : 0 ≤ H)]
    linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ f).mp a) hj.le,
      mul_le_mul_of_nonneg_right jH f.le]
  have hh (x) (hx : x ∈ S) : J*(x 7+m*(x 6+x 7)) ≤ C*feed J m E x := by
    have f := h.feed_pos hj hm he hx
    have a : x 7 / feed J m E x ≤ H := (env ⟨x,hx⟩).1
    have y : (x 6-1/l)/feed J m E x + 0.625*(x 7/feed J m E x) ≤ 8.85 :=
      (env ⟨x,hx⟩).2.2
    rw [← mul_div_assoc,← add_div,div_le_iff₀ f] at y
    have u : 1/l ≤ 8.5*(m+1/50)*E := by
      rw [div_le_iff₀ hl]
      linarith only [large,mul_le_mul_of_nonneg_right slow (mul_pos hl he).le]
    have v : m*(1/l) ≤ 8.5*(m+1/50)*feed J m E x := by
      have w : m*E ≤ feed J m E x := le_add_of_nonneg_left (mul_nonneg hj.le (h.nn x hx 5))
      linarith only [mul_le_mul_of_nonneg_left u hm.le,
        mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 8.5*(m+1/50))]
    have e : x 7+m*(x 6+x 7) ≤ (H+0.17+50*m)*feed J m E x := by
      have k := (div_le_iff₀ f).mp a
      linarith only [k,v,mul_le_mul_of_nonneg_left y hm.le,
        mul_le_mul_of_nonneg_left (k.trans (mul_le_mul_of_nonneg_right hiH f.le)) hm.le,
        mul_pos hm f]
    have n : ∀ i, 0 ≤ x i := h.nn x hx
    unfold C
    linarith only [mul_le_mul_of_nonneg_right slow
      (add_nonneg (n 7) (mul_nonneg hm.le (add_nonneg (n 6) (n 7)))),e,
      mul_le_mul_of_nonneg_right base f.le]
  intro x hx
  have a := h.rate_upper hb hi hj hm he pos ht hh x hx
  unfold C at a
  unfold discount
  linarith

#print axioms Support.growth_bound

/-- A peak above two is impossible even when both protein totals are large. -/
theorem Support.slow_peak (h : Support (rates b I J l) m E R S)
    (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 0 < m) (he : 0 < E) (slow : J ≤ 1/50) (small : m ≤ 1/50) :
    ∀ x ∈ S, l*x 6 ≤ 2 := by
  rcases le_or_gt (l*((m+J)*E)) (2/17) with low|large
  · apply h.supply hl hm _ low
    intro x hx
    have nn : ∀ i, 0 ≤ x i := h.nn x hx
    linarith only [mul_le_mul_of_nonneg_left
      (show x 5 ≤ E by linarith [(h.mass hx).1,nn 0,nn 1,nn 2,nn 3,nn 7]) hj.le]
  obtain ⟨x,hx,ma,dx⟩ := h.peak (fun x => x 6) (by fun_prop)
    (fun _ _ d => hasDerivAt_pi.mp d 6)
  have peak (y) (hy : y ∈ S) : l*y 6 ≤ l*x 6 := mul_le_mul_of_nonneg_left (ma y hy) hl.le
  intro y hy
  apply (peak y hy).trans
  by_contra! bad
  let c := h.normalized hb hi hj hl hm he slow peak
  apply c.exclude bad.le hm.le small
    (fun i => h.growth_bound hb hi hj hl hm he slow large bad.le peak i i.property)
  refine ⟨⟨x,hx⟩,?_⟩
  change (1+50*m)*(l*x 6*(x 0/feed J m E x)-x 7/feed J m E x) ≤ 1
  have f := h.feed_pos hj hm he hx
  rw [← mul_div_assoc,← sub_div,← mul_div_assoc,div_le_iff₀ f]
  simp [velocity,rates,envz_field] at dx
  have nn : ∀ i, 0 ≤ x i := h.nn x hx
  have cap : 50*J*x 5 ≤ E := by
    linarith only [mul_le_mul_of_nonneg_right slow (nn 5),
      (h.mass hx).1,nn 0,nn 1,nn 2,nn 3,nn 7]
  unfold feed
  linarith only [congrArg (fun r : ℝ => (1+50*m)*r) dx,
    mul_le_mul_of_nonneg_left cap hm.le,mul_nonneg (by positivity : 0 ≤ (1+50*m)*m) (nn 6)]

#print axioms Support.slow_peak

end
end GlobalEnvZ.Area
