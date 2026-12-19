/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZSensitivity

/-! # The small-growth limit of the exact optimal abundance -/
@[expose] public section
noncomputable section
open Filter Topology
namespace LeanTheory.CRN.Design.Growth
variable {k : Fin 11 → ℝ} {t e E : ℝ}

def star (k : Fin 11 → ℝ) :=
  Real.sqrt (Y k*((k 6+k 7)/(k 5*k 7))/(1/k 7+1/k 10))

def optRatio (k : Fin 11 → ℝ) (t e : ℝ) :=
  Real.sqrt (scaledA k t e / scaledB k t e)
def optProfile (k : Fin 11 → ℝ) (t e : ℝ) :=
  e*cost (scaledA k t e) (scaledB k t e) (scaledC k t e) (optRatio k t e)

theorem star_pos (hk : ∀ i, 0 < k i) : 0 < star k := by
  have := hk 5; have := hk 6; have := hk 7; have := hk 10; have := Y_pos hk
  unfold star
  positivity

theorem star_sq (hk : ∀ i, 0 < k i) :
    star k ^ 2 * (1/k 7+1/k 10) = Y k*((k 6+k 7)/(k 5*k 7)) := by
  have := hk 5; have := hk 6; have := hk 7; have := hk 10; have := Y_pos hk
  rw [star, Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]

theorem K_gap (hk : ∀ i, 0 < k i) (he : 0 < E) :
    K k E - K k (star k) = Y k*(1/k 7+1/k 10)*(E-star k)^2/E := by
  have := star_pos hk
  have := hk 5; have := hk 7
  unfold K
  rw [show (k 6+k 7)/(k 5*k 7*E) = (k 6+k 7)/(k 5*k 7)/E by field_simp,
      show (k 6+k 7)/(k 5*k 7*star k) = (k 6+k 7)/(k 5*k 7)/star k by field_simp]
  generalize hu : 1/k 7+1/k 10 = u
  generalize hv : (k 6+k 7)/(k 5*k 7) = v
  have h := star_sq hk
  rw [hu,hv] at h
  field_simp
  linear_combination Y k*(E-star k)*h

theorem optRatio_zero (hk : ∀ i, 0 < k i) (he : 0 < e) :
    optRatio k 0 e = Y k/star k := by
  have hy := Y_pos hk
  have hs := star_pos hk
  have := hk 5; have := hk 6; have := hk 7; have := hk 10
  have hh : 0 < H k 0 := by
    have := hk 8; have := hk 9
    unfold H
    positivity
  rw [optRatio,Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
  simp only [scaledA,scaledB,scaledF,denom,out,Q,g,b,n,
    zero_pow (by norm_num : 2 ≠ 0),zero_mul,add_zero,sub_zero,zero_div,one_mul]
  rw [div_mul_div_comm, ← sq (star k),star,Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem opt_zero (hk : ∀ i, 0 < k i) (he : 0 < e) :
    optProfile k 0 e = K k (star k) := by
  rw [← profile_zero hk (star_pos hk) he]
  simp [profile,optProfile,optRatio_zero hk he,ratio,gap,out]

theorem opt_smooth (hk : ∀ i, 0 < k i) (he : 0 < e) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => optRatio k p.1 p.2) (0, e) ∧
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => optProfile k p.1 p.2) (0, e) := by
  obtain ⟨_,_,ha,hb,hc,_⟩ := smooth_data hk (star_pos hk) he
  have := hk 5; have := hk 6; have := hk 7; have := hk 8; have := hk 9; have := hk 10
  have := Y_pos hk
  have hf : 0 < scaledF k 0 e := div_pos (by simpa [out] using Y_pos hk) (denom_zero hk he)
  have hr : 0 < optRatio k 0 e := by
    rw [optRatio_zero hk he]
    exact div_pos (Y_pos hk) (star_pos hk)
  have ha0 : 0 < scaledA k 0 e := by
    simp only [scaledA,out,zero_mul,sub_zero,H,b]
    positivity
  have hb0 : 0 < scaledB k 0 e := by
    simp only [scaledB,n,g,b,H,zero_div,add_zero]
    positivity
  have h : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => optRatio k p.1 p.2) (0,e) :=
    (ha.div hb hb0.ne').sqrt (div_pos ha0 hb0).ne'
  refine ⟨h,?_⟩
  unfold optProfile cost
  fun_prop (disch := exact hr.ne')


theorem scaled_best (hk : ∀ i, 0 < k i) (ht : 0 < t) (e : ℝ) :
    best k (t^2) (out k t e) = optRatio k t e := by
  have a : ca k (t^2) (out k t e) = t*scaledA k t e := by
    unfold ca scaledA
    rw [scale_f hk ht]
    ring
  have b' : cb k (t^2) (out k t e) = t*scaledB k t e := by
    unfold cb scaledB
    rw [scale_f hk ht]
    ring
  rw [best,a,b',mul_div_mul_left _ _ ht.ne',optRatio]

def IsBest (k : Fin 11 → ℝ) (m I E : ℝ) :=
  0 < E ∧ ∃ y, Achieves k m E I y ∧
    (∀ z F, Achieves k m F I z → z ≤ y) ∧ (∀ F, Achieves k m F I y → F = E)

theorem optimal_of_scaled (hk : ∀ i, 0 < k i) (ht : 0 < t) (he : 0 < e)
    (hy : 0 < out k t e) (hq : 0 < denom k t e)
    (hp : e * (0 + e) = optProfile k t e) :
    IsBest k (t^2) (Y k) (enzyme k (t^2) (out k t e) (optRatio k t e)) := by
  have hm : 0 < t^2 := by positivity
  have hd : 0 < D k (t^2) (out k t e) := by rw [scale_D hk]; positivity
  obtain ⟨ha,hb,hs⟩ := pos_coeff hk hm hy hd
  have hbest := scaled_best hk ht e
  have hmin : minimum k (t^2) (out k t e) = Y k := by
    have eq : regulator k (t^2) (out k t e) (best k (t^2) (out k t e)) =
        minimum k (t^2) (out k t e) := (cost_min ha hb hs _).2.mpr rfl
    rw [← eq,hbest,scale_cost hk ht]
    unfold optProfile at hp
    rw [← mul_left_cancel₀ he.ne' hp, out]
    ring
  have h := (threshold hk hm hy hd).2
  rw [hmin,hbest] at h
  refine ⟨?_,_,(h _).mpr rfl,?_,fun F => (h F).mp⟩
  · obtain ⟨_,_,hg,_,_,hu,hv⟩ := coefficients hk hm
    have := hk 7
    rw [hbest] at hs
    have hf : 0 < f k (t^2) (out k t e) := div_pos (mul_pos hm hy) hd
    unfold enzyme adp
    positivity
  · intro z F hz
    obtain ⟨hz',hd',_⟩ := (achieves_iff hk hm).mp hz
    exact le_of_not_gt fun hlt => (min_inc hk hm hy hlt hd').not_ge
      (((threshold hk hm hz' hd').1 _ _ hz).trans_eq hmin.symm)

theorem optimum_limit (hk : ∀ i, 0 < k i) :
    ∃ L : ℝ → ℝ, Tendsto L (𝓝[>] 0) (𝓝 (star k)) ∧
      ∀ᶠ m in 𝓝[>] (0:ℝ), IsBest k m (Y k) (L m) := by
  let a := root (K k (star k)) 0
  have hs := star_pos hk
  have hK := K_pos hk hs
  have ha : 0 < a := (root_spec hK 0).1
  obtain ⟨hr,hc⟩ := opt_smooth hk ha
  obtain ⟨ψ,hψ,hcψ,hp⟩ := scaled_branch (d := 0) hK hc (fun _ => opt_zero hk)
  let w := fun t => ψ (t,0)
  have hw : Tendsto w (𝓝 0) (𝓝 a) := by
    change Tendsto w _ (𝓝 (root (K k (star k)) 0))
    rw [← hψ]
    exact hcψ.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
  let L := fun t => enzyme k (t^2) (out k t (w t)) (optRatio k t (w t))
  have hw0 : w 0 = a := hψ
  have hd := (smooth_data hk hs ha).1
  have hd0 := denom_zero hk ha
  have hcomp : Tendsto (fun t => (t,w t)) (𝓝 0) (𝓝 (0,a)) := tendsto_id.prodMk_nhds hw
  have hmon : ContinuousAt w 0 := by rw [ContinuousAt,hw0]; exact hw
  have hratio : ContinuousAt (fun t => optRatio k t (w t)) 0 := by
    rw [ContinuousAt,hw0]
    have aux := hr.continuousAt.tendsto.comp hcomp
    exact aux
  have hrat : optRatio k 0 (w 0) ≠ 0 := by
    rw [hw0,optRatio_zero hk ha]
    exact (div_pos (Y_pos hk) hs).ne'
  have hdg : ContinuousAt (fun t => scaledF k t (w t)) 0 := by
    have hdc : ContinuousAt (fun t => denom k t (w t)) 0 := by
      rw [ContinuousAt,hw0]
      have aux := hd.continuousAt.tendsto.comp hcomp
      exact aux
    unfold scaledF out
    fun_prop (disch := rw [hw0]; exact hd0.ne')
  let L' := fun t => out k t (w t)/optRatio k t (w t) +
    W k t (w t)*(t*scaledF k t (w t)*(1/optRatio k t (w t)+g k (t^2))) +
    t^2*out k t (w t)/k 7
  have := hk 3; have := hk 4; have := hk 9; have := hk 10
  have hcL : ContinuousAt L' 0 := by
    unfold L' W U V b H g out
    fun_prop (disch := first | exact hrat | positivity)
  have ht : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (Real.continuous_sqrt.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with x hx using Real.sqrt_pos.mpr hx
  refine ⟨L ∘ Real.sqrt, Tendsto.comp ?_ ht, ?_⟩
  · have hL' : L' 0 = star k := by
      unfold L'
      rw [hw0,optRatio_zero hk ha]
      simp only [out,zero_pow (by norm_num : 2 ≠ 0),zero_mul,zero_div,mul_zero,add_zero,sub_zero]
      have := Y_pos hk
      field_simp
    rw [← hL']
    apply (hcL.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with t h
    unfold L enzyme adp
    rw [scale_f hk h]
    rfl
  · have hp' : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → IsBest k (t^2) (Y k) (L t) := by
      have hy : ContinuousAt (fun t => out k t (w t)) 0 := by unfold out; fun_prop
      have hpos : 0 < out k 0 (w 0) := by simpa [out] using Y_pos hk
      have hmap : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 0) (𝓝 (0,0)) :=
        tendsto_id.prodMk_nhds tendsto_const_nhds
      filter_upwards [hmap.eventually hp,hy.eventually (lt_mem_nhds hpos),
        hcomp.eventually (hd.continuousAt.eventually (lt_mem_nhds hd0))] with t p y q ht'
      exact optimal_of_scaled hk ht' p.1 y q p.2
    filter_upwards [ht.eventually (hp'.filter_mono nhdsWithin_le_nhds), self_mem_nhdsWithin]
      with m h hm
    simpa only [Real.sq_sqrt (le_of_lt hm),Function.comp_apply] using h (Real.sqrt_pos.mpr hm)

end LeanTheory.CRN.Design.Growth
