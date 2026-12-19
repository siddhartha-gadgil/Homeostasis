/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZInterior

/-! # Joint uniformity on compact parameter sets -/

@[expose] public section
noncomputable section
open Filter Topology
namespace LeanTheory.CRN.Design.Growth.Boxes

abbrev Rates := Fin 11 → ℝ
abbrev Params := ℝ × Rates × ℝ
abbrev Domain := ℝ × Params
abbrev Args := Domain × ℝ
variable {k : Rates} {E e d : ℝ}

def valid (p : Params) := (∀ i, 0 < p.2.1 i) ∧ 0 < p.2.2

theorem nearby (hk : ∀ i, 0 < k i) (hE : 0 < E) (d : ℝ) :
    ∀ᶠ p in 𝓝 ((0,d,k,E) : Domain), valid p.2 := by
  have h : ∀ᶠ p in 𝓝 ((0,d,k,E) : Domain), ∀ i, 0 < p.2.2.1 i := by
    rw [eventually_all]
    intro i
    exact (show ContinuousAt (fun p : Domain => p.2.2.1 i) (0,d,k,E) by fun_prop).eventually
      (lt_mem_nhds (hk i))
  exact h.and ((show ContinuousAt (fun p : Domain => p.2.2.2) (0,d,k,E) by fun_prop).eventually
    (lt_mem_nhds hE))

theorem smooth_data (d : ℝ) (hk : ∀ i, 0 < k i) (hE : 0 < E) (he : 0 < e) :
    ContDiffAt ℝ 2 (fun p : Args => denom p.1.2.2.1 p.1.1 p.2) ((0,d,k,E),e) ∧
    ContDiffAt ℝ 2 (fun p : Args => gap p.1.2.2.1 p.1.2.2.2 p.1.1 p.2) ((0,d,k,E),e) ∧
    ContDiffAt ℝ 2 (fun p : Args => scaledA p.1.2.2.1 p.1.1 p.2) ((0,d,k,E),e) ∧
    ContDiffAt ℝ 2 (fun p : Args => scaledB p.1.2.2.1 p.1.1 p.2) ((0,d,k,E),e) ∧
    ContDiffAt ℝ 2 (fun p : Args => scaledC p.1.2.2.1 p.1.1 p.2) ((0,d,k,E),e) ∧
    ContDiffAt ℝ 2 (fun p : Args => profile p.1.2.2.1 p.1.2.2.2 p.1.1 p.2) ((0,d,k,E),e) := by
  have := hk 1; have := hk 3; have := hk 4; have := hk 5; have := hk 7
  have := hk 9; have := hk 10
  have := hk 8
  have hY : ContDiffAt ℝ 2 (fun p : Args => Y p.1.2.2.1) ((0,d,k,E),e) := by
    unfold Y envzACRValue
    fun_prop (disch := positivity)
  have hH : ContDiffAt ℝ 2 (fun p : Args => H p.1.2.2.1 (p.1.1^2)) ((0,d,k,E),e) := by
    unfold H; fun_prop (disch := positivity)
  have hJ : ContDiffAt ℝ 2 (fun p : Args => J p.1.2.2.1 (p.1.1^2)) ((0,d,k,E),e) := by
    unfold J; fun_prop (disch := positivity)
  have hb : ContDiffAt ℝ 2 (fun p : Args => b p.1.2.2.1 (p.1.1^2)) ((0,d,k,E),e) := by
    unfold b; fun_prop (disch := positivity)
  have hw : ContDiffAt ℝ 2 (fun p : Args => W p.1.2.2.1 p.1.1 p.2) ((0,d,k,E),e) := by
    unfold W U V out; fun_prop (disch := positivity)
  have hd : ContDiffAt ℝ 2 (fun p : Args => denom p.1.2.2.1 p.1.1 p.2) ((0,d,k,E),e) := by
    unfold denom R Q g; fun_prop (disch := positivity)
  have hf : ContDiffAt ℝ 2 (fun p : Args => scaledF p.1.2.2.1 p.1.1 p.2) ((0,d,k,E),e) := by
    unfold scaledF out; fun_prop (disch := exact (denom_zero hk he).ne')
  have hg : ContDiffAt ℝ 2 (fun p : Args => gap p.1.2.2.1 p.1.2.2.2 p.1.1 p.2) ((0,d,k,E),e) := by
    unfold gap g out; fun_prop (disch := positivity)
  have hr : ContDiffAt ℝ 2 (fun p : Args => ratio p.1.2.2.1 p.1.2.2.2 p.1.1 p.2) ((0,d,k,E),e) := by
    unfold ratio out; fun_prop (disch := simpa [gap] using hE.ne')
  have ha : ContDiffAt ℝ 2 (fun p : Args => scaledA p.1.2.2.1 p.1.1 p.2) ((0,d,k,E),e) := by
    unfold scaledA out; fun_prop (disch := positivity)
  have hB : ContDiffAt ℝ 2 (fun p : Args => scaledB p.1.2.2.1 p.1.1 p.2) ((0,d,k,E),e) := by
    unfold scaledB n g; fun_prop (disch := positivity)
  have hc : ContDiffAt ℝ 2 (fun p : Args => scaledC p.1.2.2.1 p.1.1 p.2) ((0,d,k,E),e) := by
    unfold scaledC n g out; fun_prop (disch := positivity)
  refine ⟨hd,hg,ha,hB,hc,?_⟩
  have hn : ratio k E 0 e ≠ 0 := by simpa [ratio,gap,out] using (div_pos (Y_pos hk) hE).ne'
  unfold profile cost
  fun_prop (disch := exact hn)



theorem branch (hk : ∀ i, 0 < k i) (hE : 0 < E) (d : ℝ) :
    ∃ ψ : Domain → ℝ, ContDiffAt ℝ 2 ψ (0,d,k,E) ∧
      ∀ᶠ p in 𝓝 ((0,d,k,E) : Domain),
      (p.1 = 0 → ψ p = root (K p.2.2.1 p.2.2.2) p.2.1) ∧
      (0 < p.1 → Achieves p.2.2.1 (p.1^2) p.2.2.2
        (Y p.2.2.1+p.1*p.2.1) (out p.2.2.1 p.1 (ψ p))) := by
  let a := root (K k E) d
  obtain ⟨ha,he,hb⟩ := root_spec (K_pos hk hE) d
  obtain ⟨hd,hg,_,_,_,hc⟩ := smooth_data d hk hE ha
  let G := fun p : Args => p.2*(p.1.2.1+p.2)-profile p.1.2.2.1 p.1.2.2.2 p.1.1 p.2
  have H : ContDiffAt ℝ 2 G ((0,d,k,E),a) := ContDiffAt.sub (by fun_prop) hc
  have h0 : G ((0,d,k,E),a) = 0 := sub_eq_zero.mpr (he.trans (profile_zero hk hE ha).symm)
  have hder : HasDerivAt (fun r => G ((0,d,k,E),r)) (d+2*a) a := by
    have aux : HasDerivAt (fun r => r*(d+r)-K k E) (d+2*a) a := by
      convert (((hasDerivAt_id' a).mul ((hasDerivAt_id' a).const_add d)).sub_const (K k E)) using 1
      ring
    apply aux.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ha] with r hr
    exact congrArg (_ - ·) (profile_zero hk hE hr)
  obtain ⟨ψ,hψ,hcψ,hs⟩ := implicit_scalar H h0 hder hb.ne'
  refine ⟨ψ,hcψ,?_⟩
  have ht : Tendsto (fun p => (p,ψ p)) (𝓝 (0,d,k,E)) (𝓝 ((0,d,k,E),a)) := by
    rw [← hψ]; exact tendsto_id.prodMk_nhds hcψ.continuousAt
  have := hk 1; have := hk 3; have := hk 4; have := hk 8; have := hk 10
  have hy : ContinuousAt (fun p : Args => out p.1.2.2.1 p.1.1 p.2) ((0,d,k,E),a) := by
    unfold out Y envzACRValue; fun_prop (disch := positivity)
  have h1 : 0 < out k 0 a := by simpa [out] using Y_pos hk
  have h2 : 0 < gap k E 0 a := by simpa [gap] using hE
  have h3 : 0 < ψ (0,d,k,E) := by rw [hψ]; exact ha
  filter_upwards [hs,nearby hk hE d,hcψ.continuousAt.eventually (lt_mem_nhds h3),
    ht.eventually (hy.eventually (lt_mem_nhds h1)),
    ht.eventually (hd.continuousAt.eventually (lt_mem_nhds (denom_zero hk ha))),
    ht.eventually (hg.continuousAt.eventually (lt_mem_nhds h2))] with p h hv hp hy' hd' hg'
  have eq : ψ p*(p.2.1+ψ p) = profile p.2.2.1 p.2.2.2 p.1 (ψ p) := sub_eq_zero.mp h
  constructor
  · intro hz
    rw [hz,profile_zero hv.1 hv.2 hp] at eq
    have hK := K_pos hv.1 hv.2
    obtain ⟨hr,hr',_⟩ := root_spec hK p.2.1
    have hsum : 0 < p.2.1+ψ p := pos_of_mul_pos_right (eq.symm ▸ hK) hp.le
    apply mul_right_cancel₀ (add_pos hsum hr).ne'
    linarith
  · exact fun h => scale_solution hv.1 h hp hy' hd' hg' eq

def slope (ψ : Domain → ℝ) (p : Domain) := fderiv ℝ ψ p (0,1,0,0)

theorem partial_deriv {ψ : Domain → ℝ} {t : ℝ} (hc : ContDiffAt ℝ 2 ψ (t, d, k, E)) :
    HasDerivAt (fun u => ψ (t,u,k,E)) (slope ψ (t,d,k,E)) d := by
  have hl := (hasDerivAt_const d t).prodMk ((hasDerivAt_id' d).prodMk
    (hasDerivAt_const d (k,E)))
  exact (hc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt d hl


theorem local_control {ψ : Domain → ℝ} (hc : ContDiffAt ℝ 2 ψ (0, d, k, E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in 𝓝 ((0,d,k,E) : Domain),
      |ψ p-ψ (0,p.2)| ≤ C*|p.1| ∧
      |slope ψ p-slope ψ (0,p.2)| ≤ C*|p.1| := by
  have h1 : ContDiffAt ℝ 1 ψ (0,d,k,E) := hc.of_le (by norm_num)
  have h2 : ContDiffAt ℝ 1 (slope ψ) (0,d,k,E) :=
    (hc.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).clm_apply contDiffAt_const
  obtain ⟨A,S,hs,ha⟩ := h1.exists_lipschitzOnWith
  obtain ⟨B,T,ht,hb⟩ := h2.exists_lipschitzOnWith
  have hproj : Tendsto (fun p : Domain => ((0:ℝ),p.2)) (𝓝 (0,d,k,E)) (𝓝 (0,d,k,E)) :=
    tendsto_const_nhds.prodMk_nhds continuousAt_snd
  refine ⟨max (A:ℝ) B,by positivity,?_⟩
  filter_upwards [hs,ht,hproj hs,hproj ht] with p hp hq hp' hq'
  have hdist : dist p (0,p.2) = |p.1| := by simp [Prod.dist_eq]
  constructor
  · rw [← Real.dist_eq, ← hdist]
    exact (ha.dist_le_mul p hp _ hp').trans (by gcongr; exact le_max_left _ _)
  · rw [← Real.dist_eq, ← hdist]
    exact (hb.dist_le_mul p hq _ hq').trans (by gcongr; exact le_max_right _ _)

theorem estimate_local (hk : ∀ i, 0 < k i) (hE : 0 < E) (d : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in 𝓝 ((0,d,k,E) : Domain), 0 < p.1 →
      Estimate p.2.2.1 p.2.2.2 C p.1 p.2.1 := by
  obtain ⟨ψ,hc,hψ⟩ := branch hk hE d
  obtain ⟨C,hC,hb⟩ := local_control hc
  have hp : Tendsto (fun p : Domain => ((0:ℝ),p.2)) (𝓝 (0,d,k,E)) (𝓝 (0,d,k,E)) :=
    tendsto_const_nhds.prodMk_nhds continuousAt_snd
  have hs := hc.eventually (by norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [nearby hk hE d,hb,hs,hp.eventually hs,eventually_eventually_nhds.mpr hψ,
    hp.eventually (eventually_eventually_nhds.mpr hψ)] with p hv hb' hc' hc0 hnear hnear0
  obtain ⟨t,u,k',E'⟩ := p
  obtain ⟨hk',hE'⟩ := hv
  intro ht
  change 0 < t at ht
  have ht2 : 0 < t^2 := by positivity
  have hslice : (fun r => ψ (0,r,k',E')) =ᶠ[𝓝 u] root (K k' E') := by
    have hmap : Tendsto (fun r => ((0:ℝ),r,k',E')) (𝓝 u) (𝓝 (0,u,k',E')) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
    filter_upwards [hmap.eventually hnear0] with r hr
    exact hr.1 rfl
  have hu : slope ψ (0,u,k',E') = -slopeLimit (K k' E') u :=
    (partial_deriv hc0).unique ((root_deriv (K_pos hk' hE') u).congr_of_eventuallyEq hslice)
  have heq : response k' (t^2) E' (Y k'+t*u) = Y k'-t*ψ (t,u,k',E') :=
    response_eq hk' ht2 hE' ((mem_of_mem_nhds hnear).2 ht)
  change |ψ (t,u,k',E')-ψ (0,u,k',E')| ≤ C*|t| ∧
    |slope ψ (t,u,k',E')-slope ψ (0,u,k',E')| ≤ C*|t| at hb'
  rw [abs_of_pos ht, hslice.eq_of_nhds,hu] at hb'
  change Estimate k' E' C t u
  refine ⟨?_, -slope ψ (t,u,k',E'), ?_,?_⟩
  · rw [heq,show Y k'-t*ψ (t,u,k',E')-(Y k'-t*root (K k' E') u) =
        -(t*(ψ (t,u,k',E')-root (K k' E') u)) by ring,abs_neg,abs_mul,abs_of_pos ht]
    nlinarith [mul_le_mul_of_nonneg_left hb'.1 ht.le]
  · let L := fun x => (x-Y k')/t
    have hl : L (Y k'+t*u) = u := by unfold L; field_simp; ring
    have hdl : HasDerivAt L (1/t) (Y k'+t*u) :=
      ((hasDerivAt_id' _).sub_const _).div_const _
    have hd : HasDerivAt (fun r => ψ (t,r,k',E')) (slope ψ (t,u,k',E')) (L (Y k'+t*u)) := by
      rw [hl]
      exact partial_deriv hc'
    have hh := ((hd.comp _ hdl).const_mul t).const_sub (Y k')
    rw [show -(t*(slope ψ (t,u,k',E')*(1/t))) = -slope ψ (t,u,k',E') by field_simp] at hh
    apply hh.congr_of_eventuallyEq
    have hmap : Tendsto (fun x => (t,L x,k',E')) (𝓝 (Y k'+t*u)) (𝓝 (t,u,k',E')) :=
      tendsto_const_nhds.prodMk_nhds
        (Tendsto.prodMk_nhds (by simpa only [hl] using hdl.continuousAt.tendsto) tendsto_const_nhds)
    filter_upwards [hmap.eventually hnear] with x hx
    have h := response_eq hk' ht2 hE' (hx.2 ht)
    change response k' (t^2) E' (Y k'+t*L x) = _ at h
    rw [show Y k'+t*L x = x by unfold L; field_simp; ring] at h
    exact h
  · rw [show -slope ψ (t,u,k',E')-slopeLimit (K k' E') u =
        -(slope ψ (t,u,k',E')- -slopeLimit (K k' E') u) by ring,abs_neg]
    exact hb'.2



theorem compact_transition {S : Set Params} (hs : IsCompact S) (hv : ∀ p ∈ S, valid p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → ∀ p ∈ S,
      Estimate p.2.1 p.2.2 C t p.1 := by
  refine uniformize (X := Params) (P := fun C t p => Estimate p.2.1 p.2.2 C t p.1) hs ?_ ?_
  · rintro C B t p h ht ⟨h1,v,hv,h2⟩
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right h (sq_nonneg t)),v,hv,
      h2.trans (mul_le_mul_of_nonneg_right h ht.le)⟩
  · exact fun p h => estimate_local (hv p h).1 (hv p h).2 p.1


theorem interior_branch {I : ℝ} (hk : ∀ i, 0 < k i) (he : 0 < E) (hi : Y k < I) :
    ∃ ψ : Domain → ℝ, ContDiffAt ℝ 2 ψ (0,I,k,E) ∧
      ∀ᶠ p in 𝓝 ((0,I,k,E) : Domain), (p.1 = 0 → ψ p = Y p.2.2.1) ∧
        (0 < p.1 → response p.2.2.1 p.1 p.2.2.2 p.2.1 = ψ p) := by
  obtain ⟨a,ha,hp,eq⟩ := interior_base hk he hi
  obtain ⟨hw,hal,hb⟩ := closed_pos hk
  have := hk 0; have := hk 1; have := hk 5; have := hk 7
  have := hk 3; have := hk 4; have := hk 9; have := hk 10
  have hd : 0 < divisor k 0 a := by simpa [divisor] using mul_pos ha (Q_pos hk)
  have hpp : 0 < freeP k E 0 a := by simpa [freeP,free_zero hk E ha,width] using hp
  have hdiv : ContDiffAt ℝ 2 (fun p : Args => divisor p.1.2.2.1 p.1.1 p.2) ((0,I,k,E),a) := by
    have := hk 1
    unfold divisor Q g J V b H
    fun_prop (disch := positivity)
  have hy : ContDiffAt ℝ 2 (fun p : Args => freeY p.1.2.2.1 p.1.2.2.2 p.1.1 p.2) ((0,I,k,E),a) := by
    have := hk 1
    unfold freeY J U
    fun_prop (disch := first | exact hd.ne' | positivity)
  have hP : ContDiffAt ℝ 2 (fun p : Args => freeP p.1.2.2.1 p.1.2.2.2 p.1.1 p.2) ((0,I,k,E),a) := by
    unfold freeP U V b H
    fun_prop (disch := positivity)
  have hinput : ContDiffAt ℝ 2 (fun p : Args => input p.1.2.2.1 p.1.2.2.2 p.1.1 p.2)
      ((0,I,k,E),a) := by
    simp only [input,n,b,H]
    fun_prop (disch := first | exact hpp.ne' | positivity)
  let F := fun p : Args => input p.1.2.2.1 p.1.2.2.2 p.1.1 p.2 - p.1.2.1
  have hf : ContDiffAt ℝ 2 F ((0,I,k,E),a) := ContDiffAt.sub hinput (by fun_prop)
  have h0 : F ((0,I,k,E),a) = 0 := sub_eq_zero.mpr eq
  have hdr : HasDerivAt (fun r => F ((0,I,k,E),r))
      (alpha k+beta k*E/(E-width k*a)^2) a := by
    have hx := hasDerivAt_id' a
    have hr := (((hx.const_mul (alpha k)).const_add (Y k)).add
      ((hx.const_mul (beta k)).div ((hx.const_mul (width k)).const_sub E) hp.ne')).sub_const I
    apply HasDerivAt.congr_of_eventuallyEq _ (f := fun r =>
      Y k+alpha k*r+beta k*r/(E-width k*r)-I)
    swap
    · convert hr using 1
      ring
    · filter_upwards [lt_mem_nhds ha] with r hr'
      exact congrArg (· - I) (input_zero hk E hr')
  obtain ⟨w,hw0,hcw,hsol⟩ := implicit_scalar hf h0 hdr (by positivity)
  let L := fun p : Domain => (p,w p)
  have hl : L (0,I,k,E) = ((0,I,k,E),a) := Prod.ext rfl hw0
  have hcL : ContDiffAt ℝ 2 L (0,I,k,E) := contDiffAt_id.prodMk hcw
  have ht : Tendsto L (𝓝 (0,I,k,E)) (𝓝 ((0,I,k,E),a)) := hl ▸ hcL.continuousAt
  refine ⟨(fun p : Args => freeY p.1.2.2.1 p.1.2.2.2 p.1.1 p.2) ∘ L, ContDiffAt.comp _ ?_ hcL,?_⟩
  · rw [hl]; exact hy
  have hy0 : 0 < freeY k E 0 a := (free_zero hk E ha).symm ▸ Y_pos hk
  filter_upwards [nearby hk he I,hsol,
    hcw.continuousAt.eventually (lt_mem_nhds (hw0.symm ▸ ha : 0 < w (0,I,k,E))),
    ht.eventually (hdiv.continuousAt.eventually (lt_mem_nhds hd)),
    ht.eventually (hy.continuousAt.eventually (lt_mem_nhds hy0)),
    ht.eventually (hP.continuousAt.eventually (lt_mem_nhds hpp))] with p hv h hw' hd' hy' hp'
  constructor
  · intro hz
    change freeY p.2.2.1 p.2.2.2 p.1 (w p) = Y p.2.2.1
    rw [hz,free_zero hv.1 _ hw']
  · intro hm
    have sol : input p.2.2.1 p.2.2.2 p.1 (w p) = p.2.1 := sub_eq_zero.mp h
    have ha := interior_achieves (E := p.2.2.2) hv.1 hm hw' hd' hy' hp'
    rw [sol] at ha
    exact response_eq hv.1 hm hv.2 ha

theorem compact_interior {S : Set Params} (hs : IsCompact S)
    (hv : ∀ p ∈ S, valid p ∧ Y p.2.1 < p.1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in 𝓝 (0:ℝ), 0 < m → ∀ p ∈ S,
      InteriorEstimate p.2.1 p.2.2 C m p.1 := by
  refine uniformize (X := Params) (P := fun C m p => InteriorEstimate p.2.1 p.2.2 C m p.1) hs ?_ ?_
  · rintro C B t d h ht ⟨h1,v,hv,h2⟩
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right h ht.le),v,hv,
      h2.trans (mul_le_mul_of_nonneg_right h ht.le)⟩
  rintro ⟨I,k,E⟩ hi
  obtain ⟨⟨hk,he⟩,ha⟩ := hv _ hi
  obtain ⟨ψ,hc,hψ⟩ := interior_branch hk he ha
  obtain ⟨C,hC,hb⟩ := local_control hc
  have hp : Tendsto (fun p : Domain => ((0:ℝ),p.2)) (𝓝 (0,I,k,E)) (𝓝 (0,I,k,E)) :=
    tendsto_const_nhds.prodMk_nhds continuousAt_snd
  have hs' := hc.eventually (by norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,hs',hp.eventually hs',eventually_eventually_nhds.mpr hψ,
    hp.eventually (eventually_eventually_nhds.mpr hψ)] with p hb' hc' hc0 hnear hnear0
  obtain ⟨t,u,k₁,E₁⟩ := p
  intro ht
  change 0 < t at ht
  have hslice : (fun r => ψ (0,r,k₁,E₁)) =ᶠ[𝓝 u] (fun _ => Y k₁) := by
    have hmap : Tendsto (fun r => ((0:ℝ),r,k₁,E₁)) (𝓝 u) (𝓝 (0,u,k₁,E₁)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
    filter_upwards [hmap.eventually hnear0] with r hr
    exact hr.1 rfl
  have hu : slope ψ (0,u,k₁,E₁) = 0 :=
    (partial_deriv hc0).unique ((hasDerivAt_const u (Y k₁)).congr_of_eventuallyEq hslice)
  have hsol : response k₁ t E₁ =ᶠ[𝓝 u] (fun r => ψ (t,r,k₁,E₁)) := by
    have hmap : Tendsto (fun r => (t,r,k₁,E₁)) (𝓝 u) (𝓝 (t,u,k₁,E₁)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
    filter_upwards [hmap.eventually hnear] with r hr
    exact hr.2 ht
  change |ψ (t,u,k₁,E₁)-ψ (0,u,k₁,E₁)| ≤ C*|t| ∧
    |slope ψ (t,u,k₁,E₁)-slope ψ (0,u,k₁,E₁)| ≤ C*|t| at hb'
  rw [abs_of_pos ht, hslice.eq_of_nhds,hu,sub_zero] at hb'
  refine ⟨?_,_,(partial_deriv hc').congr_of_eventuallyEq hsol,hb'.2⟩
  change |response k₁ t E₁ u-Y k₁| ≤ C*t
  rw [hsol.eq_of_nhds]
  exact hb'.1

end LeanTheory.CRN.Design.Growth.Boxes
