/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZCopyDeficit

/-! # A scalar balance with two first-order filters on a compact invariant set -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Filters

open Copy.Center Set Filter

variable {α : Type*} [TopologicalSpace α] {S : Set α}
  {u v du dv : α → ℝ} {L a B U V D : ℝ}

/-- A maximum absolute value together with a point of attainment. -/
structure Peak (S : Set α) (u : α → ℝ) (U : ℝ) : Prop where
  bound : ∀ x ∈ S, |u x| ≤ U
  attained : ∃ x ∈ S, |u x| = U

omit [TopologicalSpace α] in
theorem Peak.pos (h : Peak S u U) : 0 ≤ U := by
  obtain ⟨x,_,hx⟩ := h.attained
  exact (abs_nonneg _).trans hx.le

theorem peak (hc : IsCompact S) (hne : S.Nonempty) (hu : ContinuousOn u S) :
    ∃ U : ℝ, Peak S u U := by
  obtain ⟨x,hx,h⟩ := hc.exists_isMaxOn hne hu.abs
  exact ⟨|u x|,fun y hy => h hy,x,hx,rfl⟩

omit [TopologicalSpace α] in
theorem stationary {x : α} (_hx : x ∈ S) (h : ∀ z ∈ S, |u z| ≤ |u x|)
    (g : ℝ → α) (hg : g 0 = x) (hc : ∀ t, g t ∈ S)
    (hd : HasDerivAt (fun t => u (g t)) (du x) 0) : du x = 0 := by
  rcases le_total 0 (u x) with hu|hu
  · have hm : IsLocalMax (fun t => u (g t)) 0 := by
      apply Eventually.of_forall
      intro t
      simpa only [hg,abs_of_nonneg hu] using (le_abs_self _).trans (h _ (hc t))
    exact hm.hasDerivAt_eq_zero hd
  have hm : IsLocalMin (fun t => u (g t)) 0 := by
    apply Eventually.of_forall
    intro t
    have hh := (neg_le_abs _).trans (h _ (hc t))
    rw [abs_of_nonpos hu] at hh
    simpa only [hg] using neg_le_neg_iff.mp hh
  exact hm.hasDerivAt_eq_zero hd

/-- Bound a filter and its discrepancy from instantaneous response.
The quarter is uniform in its time constant. -/
theorem track (p : Pair S u v du dv) (hu : Peak S u U) (hv : Peak S v V)
    (hL : 0 < L) (ha : 0 ≤ a) (hgain : 4 * a ≤ L ^ 2)
    (hd : ∀ x ∈ S, |du x| ≤ D)
    (he : ∀ x ∈ S, |dv x + L * v x - a * u x| ≤ L * B) :
    V ≤ a / L * U + B ∧ ∀ x ∈ S, |v x - a / L * u x| ≤ B + D / 4 := by
  obtain ⟨z,hz,hz'⟩ := hv.attained
  constructor
  · obtain ⟨g,hg,hc,_,hg'⟩ := p.path z hz
    have hh := stationary (du := dv) hz (fun w hw => (hv.bound w hw).trans hz'.ge)
      g hg hc hg'
    have h := he z hz
    rw [hh,zero_add] at h
    have h₁ := abs_add_le (L * v z - a * u z) (a * u z)
    rw [sub_add_cancel,abs_mul,abs_mul,abs_of_pos hL,abs_of_nonneg ha,hz'] at h₁
    apply le_of_mul_le_mul_left _ hL
    rw [mul_add,← mul_assoc,mul_div_cancel₀ _ hL.ne']
    linarith only [h,h₁,mul_le_mul_of_nonneg_left (hu.bound z hz) ha]
  let f := fun x => v x - a / L * u x
  obtain ⟨w,hw,hmax⟩ := p.compact.exists_isMaxOn ⟨z,hz⟩
    (p.second.sub ((continuousOn_const (c := a / L)).mul p.first)).abs
  obtain ⟨g,hg,hc,h₁,h₂⟩ := p.path w hw
  have hh := stationary (u := f) (du := fun x => dv x - a / L * du x) hw
    (fun x hx => hmax hx) g hg hc (h₂.sub (h₁.const_mul (a / L)))
  have hh' : dv w = a / L * du w := sub_eq_zero.mp hh
  have h₃ : |dv w| ≤ L * (D / 4) := by
    rw [hh',abs_mul,abs_of_nonneg (div_nonneg ha hL.le)]
    have h₄ : a / L ≤ L / 4 := (div_le_iff₀ hL).mpr (by nlinarith only [hgain])
    exact (mul_le_mul h₄ (hd w hw) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  intro x hx
  apply (show |f x| ≤ |f w| from hmax hx).trans
  apply le_of_mul_le_mul_left _ hL
  rw [← abs_of_pos hL,← abs_mul,abs_of_pos hL]
  have hf : L * f w = (dv w + L * v w - a * u w) - dv w := by
    unfold f
    rw [mul_sub,← mul_assoc L,mul_div_cancel₀ _ hL.ne']
    ring
  rw [hf,mul_add]
  exact (abs_sub _ _).trans (add_le_add (he w hw) h₃)


/-- The input and both filters vanish when their combined feedback error
is below one fourth of the sum of their peak amplitudes. -/
theorem collapse {w dw : α → ℝ} {K b C W m κ : ℝ}
    (p : Pair S u v du dv) (q : Pair S u w du dw)
    (hu : Peak S u U) (hv : Peak S v V) (hw : Peak S w W)
    (hm : 0 < m) (hL : 0 < L) (hK : 0 < K)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h₁ : 4 * a ≤ L ^ 2) (h₂ : 4 * b ≤ K ^ 2)
    (hd : ∀ x ∈ S, du x = -m * u x - v x - w x)
    (he : ∀ x ∈ S, |dv x + L * v x - a * u x| ≤ L * B)
    (hf : ∀ x ∈ S, |dw x + K * w x - b * u x| ≤ K * C)
    (hκ : 4 * κ < 1) (hBC : B + C ≤ κ * (V + W)) : U = 0 ∧ V = 0 ∧ W = 0 := by
  have hD (x) (hx : x ∈ S) : |du x| ≤ m * U + V + W := by
    rw [hd x hx]
    apply (abs_sub _ _).trans
    apply add_le_add _ (hw.bound _ hx)
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_neg,abs_of_pos hm]
    exact add_le_add (mul_le_mul_of_nonneg_left (hu.bound _ hx) hm.le) (hv.bound _ hx)
  obtain ⟨hV,hv'⟩ := track p hu hv hL ha h₁ hD he
  obtain ⟨hW,hw'⟩ := track q hu hw hK hb h₂ hD hf
  obtain ⟨z,hz,hz'⟩ := hu.attained
  obtain ⟨g,hg,hc,hg',_⟩ := p.path z hz
  have hstat := stationary (du := du) hz (fun x hx => (hu.bound x hx).trans hz'.ge)
    g hg hc hg'
  rw [hd z hz] at hstat
  have h := (abs_add_le _ _).trans (add_le_add (hv' z hz) (hw' z hz))
  rw [show v z - a / L * u z + (w z - b / K * u z) =
    -((m + a / L + b / K) * u z) by linarith only [hstat],
    abs_neg,abs_mul,abs_of_pos (by positivity : 0 < m + a / L + b / K),hz'] at h
  have hzero : V + W = 0 := by
    apply le_antisymm _ (add_nonneg hv.pos hw.pos)
    by_contra! hp
    linarith only [h,hV,hW,hBC,mul_lt_mul_of_pos_right hκ hp,mul_nonneg hm.le hu.pos]
  have hU : U = 0 := by
    apply le_antisymm _ hu.pos
    apply le_of_mul_le_mul_left _ hm
    linarith only [h,hzero,hBC,congrArg (fun z => κ * z) hzero,
      mul_nonneg (div_nonneg ha hL.le) hu.pos,mul_nonneg (div_nonneg hb hK.le) hu.pos]
  exact ⟨hU,by linarith only [hzero,hv.pos,hw.pos],by linarith only [hzero,hv.pos,hw.pos]⟩

end LeanTheory.CRN.Design.Critical.Filters
