/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZScaling
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Uniform response and sensitivity of the diluted EnvZ model -/

@[expose] public section
noncomputable section
open Filter Topology
namespace LeanTheory.CRN.Design.Growth

variable {k : Fin 11 → ℝ} {m E I y t d : ℝ}

open Classical in
/-- The free output of the positive equilibrium. Used only for attainable totals. -/
def response (k : Fin 11 → ℝ) (m E I : ℝ) :=
  if h : ∃ y, Achieves k m E I y then h.choose else 0

theorem response_eq (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E)
    (h : Achieves k m E I y) : response k m E I = y := by
  classical
  have ex : ∃ z, Achieves k m E I z := ⟨y,h⟩
  rw [response,dite_eq_left ex]
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨z,hz,eq⟩ := ex.choose_spec
  have hi : 0 < I := by
    obtain ⟨hy,hd,s,hs,_,hi⟩ := (achieves_iff hk hm).mp ⟨x,hx,rfl⟩
    obtain ⟨ha,hb,_⟩ := pos_coeff hk hm hy hd
    obtain ⟨_,_,hg,hb',hn,_,_⟩ := coefficients hk hm
    have := hk 7
    have hf : 0 < f k m (x 6) := div_pos (mul_pos hm hy) hd
    rw [hi]
    unfold regulator cost cc
    positivity
  exact eq.symm.trans (congrFun ((unique_equilibrium hk hm he hi).unique hz hx) 6)

def partialI (ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := fderiv ℝ ψ p (0,1)

theorem partial_deriv {ψ : ℝ × ℝ → ℝ} (hc : ContDiffAt ℝ 2 ψ (t, d)) :
    HasDerivAt (fun u => ψ (t,u)) (partialI ψ (t, d)) d :=
  ((hc.differentiableAt (by norm_num)).hasFDerivAt.comp d
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t d)).hasDerivAt

theorem local_control {ψ : ℝ × ℝ → ℝ} (hc : ContDiffAt ℝ 2 ψ (0, d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in 𝓝 ((0,d) : ℝ × ℝ),
      |ψ p-ψ (0,p.2)| ≤ C*|p.1| ∧
      |partialI ψ p-partialI ψ (0,p.2)| ≤ C*|p.1| := by
  have h1 : ContDiffAt ℝ 1 ψ (0,d) := hc.of_le (by norm_num)
  have h2 : ContDiffAt ℝ 1 (partialI ψ) (0,d) :=
    (hc.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).clm_apply contDiffAt_const
  obtain ⟨A,S,hs,ha⟩ := h1.exists_lipschitzOnWith
  obtain ⟨B,T,ht,hb⟩ := h2.exists_lipschitzOnWith
  have hproj : Tendsto (fun p : ℝ × ℝ => ((0:ℝ),p.2)) (𝓝 (0,d)) (𝓝 (0,d)) :=
    tendsto_const_nhds.prodMk_nhds continuousAt_snd
  refine ⟨max (A:ℝ) B,by positivity,?_⟩
  filter_upwards [hs,ht,hproj hs,hproj ht] with p hp hq hp' hq'
  have hdist : dist p (0,p.2) = |p.1| := by simp [Prod.dist_eq]
  constructor
  · rw [← Real.dist_eq, ← hdist]
    exact (ha.dist_le_mul p hp _ hp').trans (by gcongr; exact le_max_left _ _)
  · rw [← Real.dist_eq, ← hdist]
    exact (hb.dist_le_mul p hq _ hq').trans (by gcongr; exact le_max_right _ _)

def slopeLimit (L d : ℝ) := (1-d/Real.sqrt (d^2+4*L))/2

theorem root_deriv {L : ℝ} (hL : 0 < L) (d : ℝ) :
    HasDerivAt (root L) (-slopeLimit L d) d := by
  have h : 0 < d^2+4*L := by positivity
  have hx := hasDerivAt_id' d
  unfold root slopeLimit
  convert ((((hx.pow 2).add_const (4*L)).sqrt h.ne').sub hx).div_const 2 using 1
  simp
  ring

def Estimate (k : Fin 11 → ℝ) (E C t d : ℝ) :=
  |response k (t^2) E (Y k+t*d) - (Y k-t*root (K k E) d)| ≤ C*t^2 ∧
  ∃ v, HasDerivAt (response k (t^2) E) v (Y k+t*d) ∧ |v-slopeLimit (K k E) d| ≤ C*t


theorem estimate_local (hk : ∀ i, 0 < k i) (hE : 0 < E) (d : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in 𝓝 ((0,d) : ℝ × ℝ), 0 < p.1 → Estimate k E C p.1 p.2 := by
  obtain ⟨ψ,_,hc,hψ⟩ := transition hk hE d
  obtain ⟨C,hC,hb⟩ := local_control hc
  have hp : Tendsto (fun p : ℝ × ℝ => ((0:ℝ),p.2)) (𝓝 (0,d)) (𝓝 (0,d)) :=
    tendsto_const_nhds.prodMk_nhds continuousAt_snd
  have hs := hc.eventually (by norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,hs,hp.eventually hs,eventually_eventually_nhds.mpr hψ,
    hp.eventually (eventually_eventually_nhds.mpr hψ)] with p hb' hc' hc0 hnear hnear0
  obtain ⟨t,u⟩ := p
  intro ht
  change 0 < t at ht
  have ht2 : 0 < t^2 := by positivity
  have hslice : (fun r => ψ (0,r)) =ᶠ[𝓝 u] root (K k E) := by
    have hmap : Tendsto (fun r => ((0:ℝ),r)) (𝓝 u) (𝓝 (0,u)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hmap.eventually hnear0] with r hr
    exact hr.1 rfl
  have hu : partialI ψ (0,u) = -slopeLimit (K k E) u :=
    (partial_deriv hc0).unique ((root_deriv (K_pos hk hE) u).congr_of_eventuallyEq hslice)
  have heq : response k (t^2) E (Y k+t*u) = Y k-t*ψ (t,u) :=
    response_eq hk ht2 hE ((mem_of_mem_nhds hnear).2 ht)
  change |ψ (t,u)-ψ (0,u)| ≤ C*|t| ∧ |partialI ψ (t,u)-partialI ψ (0,u)| ≤ C*|t| at hb'
  rw [abs_of_pos ht, hslice.eq_of_nhds,hu] at hb'
  change Estimate k E C t u
  refine ⟨?_, -partialI ψ (t,u), ?_,?_⟩
  · rw [heq,show Y k-t*ψ (t,u)-(Y k-t*root (K k E) u) =
        -(t*(ψ (t,u)-root (K k E) u)) by ring,abs_neg,abs_mul,abs_of_pos ht]
    nlinarith [mul_le_mul_of_nonneg_left hb'.1 ht.le]
  · let L := fun x => (x-Y k)/t
    have hl : L (Y k+t*u) = u := by unfold L; field_simp; ring
    have hdl : HasDerivAt L (1/t) (Y k+t*u) :=
      ((hasDerivAt_id' _).sub_const _).div_const _
    have hd : HasDerivAt (fun r => ψ (t,r)) (partialI ψ (t,u)) (L (Y k+t*u)) := by
      rw [hl]
      exact partial_deriv hc'
    have hh := ((hd.comp _ hdl).const_mul t).const_sub (Y k)
    rw [show -(t*(partialI ψ (t,u)*(1/t))) = -partialI ψ (t,u) by field_simp] at hh
    apply hh.congr_of_eventuallyEq
    have hmap : Tendsto (fun x => (t,L x)) (𝓝 (Y k+t*u)) (𝓝 (t,u)) :=
      tendsto_const_nhds.prodMk_nhds (by simpa only [hl] using hdl.continuousAt.tendsto)
    filter_upwards [hmap.eventually hnear] with x hx
    have h := response_eq hk ht2 hE (hx.2 ht)
    change response k (t^2) E (Y k+t*L x) = _ at h
    rw [show Y k+t*L x = x by unfold L; field_simp; ring] at h
    exact h
  · rw [show -partialI ψ (t,u)-slopeLimit (K k E) u =
        -(partialI ψ (t,u)- -slopeLimit (K k E) u) by ring,abs_neg]
    exact hb'.2


theorem uniformize {X : Type*} [TopologicalSpace X] {P : ℝ → ℝ → X → Prop}
    {S : Set X} (hs : IsCompact S)
    (mono : ∀ {C B t d}, C ≤ B → 0 < t → P C t d → P B t d)
    (localBound : ∀ d ∈ S, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in 𝓝 ((0, d) : ℝ × X),
      0 < p.1 → P C p.1 p.2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → ∀ d ∈ S, P C t d := by
  refine hs.induction_on (p := fun Z =>
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → ∀ d ∈ Z, P C t d) ?_ ?_ ?_ ?_
  · exact ⟨0,le_rfl,Eventually.of_forall (by simp)⟩
  · rintro s u h ⟨C,hc,hw⟩
    exact ⟨C,hc,hw.mono fun t ht hp d hd => ht hp d (h hd)⟩
  · rintro s u ⟨A,ha,h1⟩ ⟨B,hb,h2⟩
    refine ⟨max A B,ha.trans (le_max_left _ _),?_⟩
    filter_upwards [h1,h2] with t h g
    rintro ht d (hd|hd)
    · exact mono (le_max_left _ _) ht (h ht d hd)
    · exact mono (le_max_right _ _) ht (g ht d hd)
  · intro d hd
    obtain ⟨C,hc,hw⟩ := localBound d hd
    rw [nhds_prod_eq,eventually_prod_iff] at hw
    obtain ⟨a,ha,b,hb,h⟩ := hw
    exact ⟨{x | b x},mem_nhdsWithin_of_mem_nhds hb,C,hc,ha.mono fun t ht hp u hu => h ht hu hp⟩

theorem uniform_transition (hk : ∀ i, 0 < k i) (hE : 0 < E) {S : Set ℝ} (hs : IsCompact S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → ∀ d ∈ S, Estimate k E C t d := by
  refine uniformize hs ?_ fun d _ => estimate_local hk hE d
  rintro C B t d h ht ⟨h1,v,hv,h2⟩
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right h (sq_nonneg t)),v,hv,
    h2.trans (mul_le_mul_of_nonneg_right h ht.le)⟩

theorem threshold_law (hk : ∀ i, 0 < k i) (hE : 0 < E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in 𝓝 (0:ℝ), 0 < m →
      |response k m E (Y k) - (Y k - Real.sqrt (K k E)*Real.sqrt m)| ≤ C*m ∧
      ∃ v, HasDerivAt (response k m E) v (Y k) ∧ |v-1/2| ≤ C*Real.sqrt m := by
  obtain ⟨C,hc,h⟩ := uniform_transition hk hE (isCompact_singleton (x := (0:ℝ)))
  have ht : Tendsto Real.sqrt (𝓝 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0)
  refine ⟨C,hc,?_⟩
  filter_upwards [ht.eventually h] with m hm hp
  have hr : root (K k E) 0 = Real.sqrt (K k E) := by
    simp only [root, zero_pow (by norm_num : 2 ≠ 0),zero_add,sub_zero,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    rw [show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]]; ring
  have h' := hm (Real.sqrt_pos.mpr hp) 0 rfl
  simpa [Estimate,hr,slopeLimit,Real.sq_sqrt hp.le,mul_comm (Real.sqrt m)] using h'

theorem unit_threshold :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in 𝓝 (0:ℝ), 0 < m →
      |response (fun _ => 1) m 1 1 - (1 - 2*Real.sqrt (2*m))| ≤ C*m ∧
      ∃ v, HasDerivAt (response (fun _ => 1) m 1) v 1 ∧ |v-1/2| ≤ C*Real.sqrt m := by
  have h := threshold_law (k := fun _ => 1) (by intro i; norm_num) (E := 1) zero_lt_one
  norm_num [K,Y,envzACRValue] at h
  have hs : Real.sqrt 8 = 2*Real.sqrt 2 := by
    rw [show (8:ℝ) = 4*2 by norm_num, Real.sqrt_mul (by norm_num)]
    rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  simpa only [hs,mul_assoc,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] using h

end LeanTheory.CRN.Design.Growth
