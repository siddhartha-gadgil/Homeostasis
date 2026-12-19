/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZSensitivity
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Sufficient conditions for a unique abundance optimum and threshold power laws -/

@[expose] public section
noncomputable section
open Filter Topology
namespace LeanTheory.CRN.Design.Growth

/-- For a given target, an inverse chart with one increasing and one decreasing
resource term. Different chart coordinates must represent different abundances. -/
structure Chart (hit : ℝ → ℝ → Prop) where
  A : ℝ
  B : ℝ
  C : ℝ
  enzyme : ℝ → ℝ
  ha : 0 < A
  hb : 0 < B
  pos : ∀ s, 0 < s → 0 < enzyme s
  anti : ∀ s t, 0 < s → s < t → enzyme t < enzyme s
  iff_hit : ∀ E I, hit E I ↔ ∃ s, 0 < s ∧ E = enzyme s ∧ I = cost A B C s

namespace Chart
variable {hit : ℝ → ℝ → Prop} (c : Chart hit)

def floor := c.C + 2 * Real.sqrt (c.A * c.B)

theorem sharp :
    (∀ E I, hit E I → c.floor ≤ I) ∧
    ∃ E, 0 < E ∧ hit E c.floor ∧ ∀ F, hit F c.floor → F = E := by
  let s := Real.sqrt (c.A/c.B)
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos c.ha c.hb)
  constructor
  · intro E I h
    obtain ⟨t,ht,_,rfl⟩ := (c.iff_hit E I).mp h
    exact (cost_min c.ha c.hb ht _).1
  · refine ⟨c.enzyme s,c.pos _ hs,(c.iff_hit _ _).mpr
      ⟨s,hs,rfl,((cost_min c.ha c.hb hs _).2.mpr rfl).symm⟩,?_⟩
    intro F h
    obtain ⟨t,ht,hf,hi⟩ := (c.iff_hit F _).mp h
    exact hf.trans (congrArg c.enzyme ((cost_min c.ha c.hb ht _).2.mp hi.symm))

theorem pair {I : ℝ} (h : c.floor < I) :
    ∃ L R, 0 < L ∧ L < R ∧ ∀ E, hit E I ↔ E = L ∨ E = R := by
  obtain ⟨l,u,hl,hlu,roots⟩ := cost_two c.ha c.hb (C := c.C) h
  have hu := hl.trans hlu
  refine ⟨_,_,c.pos _ hu,c.anti _ _ hl hlu,?_⟩
  intro E
  rw [c.iff_hit]
  constructor
  · rintro ⟨t,ht,rfl,hi⟩
    rcases (roots t ht).mp hi.symm with rfl|rfl
    · exact .inr rfl
    · exact .inl rfl
  · rintro (rfl|rfl)
    · exact ⟨u,hu,rfl,((roots u hu).mpr (.inr rfl)).symm⟩
    · exact ⟨l,hl,rfl,((roots l hl).mpr (.inl rfl)).symm⟩
end Chart

def Peak (hit : ℝ → ℝ → ℝ → Prop) (I : ℝ) :=
  ∃ y E, 0 < y ∧ 0 < E ∧ hit E I y ∧
    (∀ z F, hit F I z → z ≤ y) ∧ (∀ F, hit F I y → F = E) ∧
    ∀ z, 0 < z → z < y → ∃ L R, 0 < L ∧ L < R ∧ ∀ F, hit F I z ↔ F = L ∨ F = R

theorem peak_of_charts {hit : ℝ → ℝ → ℝ → Prop} {ok : ℝ → Prop}
    (charts : ∀ y, ok y → Chart (fun E I => hit E I y))
    (positive : ∀ y, ok y → 0 < y) (valid : ∀ E I y, hit E I y → ok y)
    (down : ∀ y z, ok y → 0 < z → z < y → ok z)
    (inc : ∀ y z hy hz, y < z → (charts y hy).floor < (charts z hz).floor)
    {I : ℝ} (attain : ∃ y, ∃ hy : ok y, (charts y hy).floor = I) : Peak hit I := by
  obtain ⟨y,hy,rfl⟩ := attain
  obtain ⟨E,hE,h,hunique⟩ := (charts y hy).sharp.2
  refine ⟨y,E,positive _ hy,hE,h,?_,hunique,?_⟩
  · intro z F hz
    have h' := valid _ _ _ hz
    exact le_of_not_gt fun hlt => (inc y z hy h' hlt).not_ge
      ((charts z h').sharp.1 _ _ hz)
  · intro z hz hlt
    have h' := down y z hy hz hlt
    exact (charts z h').pair (inc z y h' hy hlt)

/-- After rescaling the deficit to t e and dilution to t^n, a positive regular
coefficient gives a 1/n power law. The chart hypothesis supplies positivity
and reconstruction in the original model. -/
theorem power_law {n : ℕ} (hn : 0 < n) {L Y : ℝ} (hL : 0 < L)
    {P : ℝ × ℝ → ℝ} {hit : ℝ → ℝ → Prop}
    (hc : ContDiffAt ℝ 2 P (0, L ^ ((n : ℝ)⁻¹)))
    (hp : ∀ r, 0 < r → P (0, r) = L)
    (lift : ∀ᶠ p in 𝓝 ((0, L ^ ((n : ℝ)⁻¹)) : ℝ × ℝ), 0 < p.1 →
      p.2 ^ n = P p → hit (p.1 ^ n) (Y - p.1 * p.2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in 𝓝 (0:ℝ), 0 < m → ∃ y, hit m y ∧
      |y - (Y - m ^ ((n : ℝ)⁻¹) * L ^ ((n : ℝ)⁻¹))| ≤ C * (m ^ ((n : ℝ)⁻¹))^2 := by
  let a := L ^ ((n : ℝ)⁻¹)
  have ha : 0 < a := Real.rpow_pos_of_pos hL _
  let F := fun p : ℝ × ℝ => p.2^n-P p
  have hf : ContDiffAt ℝ 2 F (0,a) := ContDiffAt.sub (by fun_prop) hc
  have h0 : F (0,a) = 0 := sub_eq_zero.mpr
    ((Real.rpow_inv_natCast_pow hL.le hn.ne').trans (hp a ha).symm)
  have hd : HasDerivAt (fun r => F (0,r)) (n*a^(n-1)*1) a := by
    apply (((hasDerivAt_id' a).pow n).sub_const L).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ha] with r hr
    exact congrArg (_ - ·) (hp r hr)
  obtain ⟨ψ,hψ,hcψ,hs⟩ := implicit_scalar hf h0 hd (by positivity)
  obtain ⟨C,S,hS,hC⟩ := (hcψ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).exists_lipschitzOnWith
  have ht : Tendsto (fun t => (t,ψ t)) (𝓝 0) (𝓝 (0,a)) := by
    rw [← hψ]; exact tendsto_id.prodMk_nhds hcψ.continuousAt
  have hr : Tendsto (fun m : ℝ => m ^ ((n : ℝ)⁻¹)) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun m : ℝ => m ^ ((n : ℝ)⁻¹)) 0 := by fun_prop (disch := positivity)
    simpa [Real.zero_rpow (by positivity : (n : ℝ)⁻¹ ≠ 0)] using h.tendsto
  refine ⟨C,C.coe_nonneg,?_⟩
  filter_upwards [hr.eventually hs,hr.eventually (ht.eventually lift),hr hS] with m h h' hm hm'
  let t := m ^ ((n : ℝ)⁻¹)
  have hp' := Real.rpow_pos_of_pos hm' ((n : ℝ)⁻¹)
  have hh := h' hp' (sub_eq_zero.mp h)
  change hit (t^n) (Y-t*ψ t) at hh
  rw [show t^n = m from Real.rpow_inv_natCast_pow hm'.le hn.ne'] at hh
  refine ⟨_,hh,?_⟩
  have hb := hC.dist_le_mul t hm 0 (mem_of_mem_nhds hS)
  simp only [Real.dist_eq,hψ,sub_zero,abs_of_pos (show 0 < t from hp')] at hb
  change |Y-t*ψ t-(Y-t*a)| ≤ (C:ℝ)*t^2
  rw [show Y-t*ψ t-(Y-t*a) = -(t*(ψ t-a)) by ring,abs_neg,abs_mul,abs_of_pos hp']
  exact (mul_le_mul_of_nonneg_left hb hp'.le).trans_eq (by ring)

theorem square_law {L Y : ℝ} (hL : 0 < L) {P : ℝ × ℝ → ℝ} {hit : ℝ → ℝ → Prop}
    (hc : ContDiffAt ℝ 2 P (0, Real.sqrt L))
    (hp : ∀ r, 0 < r → P (0, r) = L)
    (lift : ∀ᶠ p in 𝓝 ((0, Real.sqrt L) : ℝ × ℝ), 0 < p.1 →
      p.2 ^ 2 = P p → hit (p.1 ^ 2) (Y - p.1 * p.2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in 𝓝 (0:ℝ), 0 < m → ∃ y, hit m y ∧
      |y - (Y - Real.sqrt m * Real.sqrt L)| ≤ C * m := by
  have h := power_law (n := 2) (by norm_num) hL (P := P) (hit := hit) (Y := Y)
  have hs (x : ℝ) : x ^ ((↑(2:ℕ) : ℝ)⁻¹) = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow,one_div]; norm_num
  simp only [hs] at h
  obtain ⟨C,hc',hw⟩ := h hc hp lift
  refine ⟨C,hc',hw.mono ?_⟩
  intro m hm hpos
  simpa only [Real.sq_sqrt hpos.le] using hm hpos

def adpChart {k : Fin 11 → ℝ} {m y : ℝ} (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : 0 < y) (hd : 0 < D k m y) :
    Chart (fun E I => Achieves k m E I y) where
  A := ca k m y
  B := cb k m y
  C := cc k m y
  enzyme := enzyme k m y
  ha := (pos_coeff hk hm hy hd).1
  hb := (pos_coeff hk hm hy hd).2.1
  pos := by
    intro s hs
    obtain ⟨_,_,hg,_,_,hu,hv⟩ := coefficients hk hm
    have := hk 7
    have hf : 0 < f k m y := div_pos (mul_pos hm hy) hd
    unfold enzyme adp
    positivity
  anti := fun _ _ hs hst => enzyme_anti hk hm hy hd hs hst
  iff_hit := fun _ _ => by rw [achieves_iff hk hm, and_iff_right hy, and_iff_right hd]; rfl

end LeanTheory.CRN.Design.Growth
