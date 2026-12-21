/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZCriticalCone

/-! # Exclusion of recurrent motion near critical abundance -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical

open Phase Sensor Filter Set
open scoped Topology

variable {k : Fin 11 → ℝ} {E R m : ℝ} {S : Set State}

theorem trap (hk : ∀ i, 0 < k i) (hE : 0 < E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m R : ℝ, 0 ≤ m → m < δ → |R - Growth.Y k| < δ →
      ∀ S : Set State, Core k m E R S → ∀ x ∈ S,
        dist x (corner E (Growth.Y k)) < ε ∧ W k x < E := by
  have hs := Growth.Y_pos hk
  obtain ⟨p⟩ := estimate hk hE (half_pos hs) (show 0 < Growth.Y k + 1 by positivity)
  have ht := (coeff hk).2.1
  have hd := (coeff hk).2.2.2
  let A := 1 + 1 / τ k
  have hA : 0 < A := by unfold A; positivity
  let r := min (ε / (4 * A)) (E / 2)
  have hr : 0 < r := by unfold r; positivity
  let u := p.rate * r / 2 / (k 8 * β k)
  let v := p.rate * r ^ 2 / 2 / (E + (Growth.Y k + 1))
  have hp := p.pos
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  let δ := min (min 1 (Growth.Y k / 2)) (min (ε / 2) (min u v))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  intro m R hm hm' hR S hS x hx
  have h := max_lt hm' hR
  unfold δ at h
  simp only [lt_min_iff,max_lt_iff] at h
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄,h₅⟩ := h
  have hl : Growth.Y k / 2 ≤ R := by linarith [(abs_lt.mp h₂.2).1]
  have hh : R ≤ Growth.Y k + 1 := by linarith [(abs_lt.mp h₁.2).2]
  obtain ⟨z,hz,hmax⟩ := hS.compact.exists_isMaxOn ⟨x,hx⟩ p.cont.continuousOn
  obtain ⟨g,hg,hcl,dg⟩ := hS.lift z hz
  obtain ⟨b,db,hb⟩ := p.decay g 0 R m (hS.nonneg _ (hcl 0)) (hS.totals _ (hcl 0))
    hl hh hm h₁.1.le (dg 0)
  have he : IsLocalMax (fun t => p.V (g t)) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp
    rw [hg]
    exact hmax (hcl t)
  rw [he.hasDerivAt_eq_zero db,hg] at hb
  have hz' : W k z < r := by
    by_contra! hw
    have hw' := hr.trans_le hw
    have h₆ : k 8 * β k * max (R - Growth.Y k) 0 < p.rate * r / 2 := by
      rw [mul_comm,← lt_div_iff₀ hd]
      exact max_lt ((le_abs_self _).trans_lt h₄.2) hu
    have h₇ : m * (E + R) < p.rate * r ^ 2 / 2 :=
      (mul_le_mul_of_nonneg_left (add_le_add_right hh E) hm).trans_lt
        ((lt_div_iff₀ (by positivity)).mp h₅.1)
    linarith only [hb,h₇,mul_lt_mul_of_pos_right h₆ hw',
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hw 2) hp.le,
      mul_le_mul_of_nonneg_left hw (mul_pos hp hw').le]
  have hx' : W k x < 2 * r := by
    linarith only [(p.bounds _ R (hS.nonneg x hx) (hS.totals x hx) hl hh).1,
      show p.V x ≤ p.V z from hmax hx,
      (p.bounds _ R (hS.nonneg z hz) (hS.totals z hz) hl hh).2,hz']
  refine ⟨?_,by linarith only [hx',show r ≤ E / 2 from min_le_right _ _]⟩
  have hdist : dist (corner E R) (corner E (Growth.Y k)) ≤ |R - Growth.Y k| := by
    rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    intro i
    fin_cases i <;> simp [corner,Real.norm_eq_abs,abs_nonneg]
  apply lt_of_le_of_lt (dist_triangle _ (corner E R) _)
  have hdx : dist x (corner E R) ≤ A * W k x :=
    corner_distance hk x (hS.nonneg x hx) (hS.totals x hx)
  have h₆ : r * (4 * A) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  linarith only [hdx,hdist,h₃.2,h₆,mul_lt_mul_of_pos_left hx' hA]


theorem Core.adp (hk : ∀ i, 0 < k i) (hE : 0 < E) (hS : Core k 0 E R S)
    (z : State) (hz : z ∈ S) (hw : 0 < W k z) : 0 < z 0 := by
  have hn := hS.nonneg z hz
  have ht := hS.totals z hz
  obtain ⟨g,hg,hcl,dg⟩ := hS.lift z hz
  have hd (i) (hi : z i = 0) : velocity k 0 E R z i = 0 := by
    have hmin : IsLocalMin (fun t => g t i) 0 := by
      apply Eventually.of_forall
      intro t
      dsimp only
      rw [hg,hi]
      exact hS.nonneg _ (hcl t) i
    simpa only [hg] using hmin.hasDerivAt_eq_zero (hasDerivAt_pi.mp (dg 0) i)
  by_contra! h
  have ha := le_antisymm h (hn 0)
  have h₀ := hd 0 ha
  simp only [Phase.velocity, Fin.isValue, envz_field, Nat.succ_eq_add_one, Nat.reduceAdd,
    ha, mul_zero, zero_add, zero_mul, sub_zero, zero_sub, neg_mul, add_zero,
    Matrix.cons_val_zero, sub_self] at h₀
  have h₁ : z 1 = 0 := by
    by_contra h
    linarith only [h₀,mul_pos (hk 1) (lt_of_le_of_ne (hn 1) (Ne.symm h)),
      mul_nonneg (hk 9).le (hn 7),mul_nonneg (hk 10).le (hn 7)]
  have h₇ : z 7 = 0 := by
    by_contra h
    linarith only [h₀,mul_pos (hk 9) (lt_of_le_of_ne (hn 7) (Ne.symm h)),
      mul_nonneg (hk 1).le (hn 1),mul_nonneg (hk 10).le (hn 7)]
  have e := hd 1 h₁
  simp only [Phase.velocity, Fin.isValue, envz_field, Nat.succ_eq_add_one, Nat.reduceAdd,
    ha, mul_zero, zero_add, h₁, add_zero, zero_mul, sub_zero, sub_self, zero_sub, neg_mul,
    Matrix.cons_val_one, Matrix.cons_val_zero] at e
  have h₂ : z 2 = 0 := by
    by_contra h
    linarith only [e,mul_pos (hk 3) (lt_of_le_of_ne (hn 2) (Ne.symm h)),
      mul_nonneg (hk 7).le (hn 5)]
  have h₅ : z 5 = 0 := by
    by_contra h
    linarith only [e,mul_pos (hk 7) (lt_of_le_of_ne (hn 5) (Ne.symm h)),
      mul_nonneg (hk 3).le (hn 2)]
  have he : z 0 + z 1 + z 2 + z 3 + z 5 + z 7 = E := congrFun ht 0
  have h₃ : z 3 = E := by linarith
  have h₄ := hd 5 h₅
  simp only [Phase.velocity, Fin.isValue, envz_field, Nat.succ_eq_add_one, Nat.reduceAdd,
    neg_mul, h₅, mul_zero, add_zero, h₃, sub_zero, Matrix.cons_val, sub_self, mul_eq_zero,
    (hk 5).ne', hE.ne', or_self, false_or] at h₄
  simp [W,ha,h₁,h₂,h₄,h₅,h₇] at hw

private theorem stationary (hk : ∀ i, 0 < k i) (hS : Core k m E R S)
    (z : State) (hz : z ∈ S) (hext : IsMinOn (W k) S z ∨ IsMaxOn (W k) S z) :
    k 8 * β k * z 0 * (z 6 - Growth.Y k) + m * (E + R - W k z) = 0 := by
  obtain ⟨g,hg,hcl,dg⟩ := hS.lift z hz
  have der := W_deriv (k := k) g _ 0 (hasDerivAt_pi.mp (dg 0))
  rw [hg,drift hk] at der
  rcases hext with h | h
  · have hh : IsLocalMin (fun t => W k (g t)) 0 := by
      apply Eventually.of_forall
      intro t
      dsimp only
      rw [hg]
      exact h (hcl t)
    exact hh.hasDerivAt_eq_zero der
  · have hh : IsLocalMax (fun t => W k (g t)) 0 := by
      apply Eventually.of_forall
      intro t
      dsimp only
      rw [hg]
      exact h (hcl t)
    exact hh.hasDerivAt_eq_zero der

/-- Every compact invariant set near the critical parameter is a singleton
once the closed, fully phosphorylated state has been excluded. -/
theorem isolation (hk : ∀ i, 0 < k i) (hE : 0 < E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m R : ℝ, 0 ≤ m → m < δ → 0 < R → |R - Growth.Y k| < δ →
      ∀ S : Set State, Core k m E R S → (m = 0 → ∀ z ∈ S, 0 < W k z) → S.Subsingleton := by
  obtain ⟨ε,hε,ha⟩ := alignment hk hE
  obtain ⟨δ,hδ,ht⟩ := trap hk hE hε
  refine ⟨δ,hδ,?_⟩
  intro m R hm hm' hR hr S hS hclosed u hu v hv
  have hn := ht m R hm hm' hr S hS
  have ho := ha m R hm S hS (fun z hz => (hn z hz).1)
  obtain ⟨x,hx,hmax⟩ := hS.compact.exists_isMaxOn ⟨u,hu⟩ (continuous_W k).continuousOn
  obtain ⟨y,hy,hmin⟩ := hS.compact.exists_isMinOn ⟨u,hu⟩ (continuous_W k).continuousOn
  have ex := stationary hk hS x hx (Or.inr hmax)
  have ey := stationary hk hS y hy (Or.inl hmin)
  have hd := (coeff hk).2.2.2
  have hp : 0 < y 0 := by
    rcases hm.eq_or_lt with e|e
    · subst m
      exact Core.adp hk hE hS y hy (hclosed rfl y hy)
    by_contra! h
    rw [le_antisymm h (hS.nonneg y hy 0),mul_zero,zero_mul,zero_add] at ey
    exact (mul_pos e (show 0 < E + R - W k y by linarith [(hn y hy).2])).ne' ey
  have hs : y 6 ≤ Growth.Y k := by
    by_contra! h
    exact (add_pos_of_pos_of_nonneg (mul_pos (mul_pos hd hp) (sub_pos.mpr h))
      (mul_nonneg hm (by linarith [(hn y hy).2] : 0 ≤ E + R - W k y))).ne' ey
  have hxy : x = y := by
    by_contra h
    obtain ⟨h₀,h₆⟩ := ho x hx y hy h (hmin hx)
    linarith only [ex,ey,mul_lt_mul_of_pos_left h₆ (mul_pos hd (hp.trans h₀)),
      mul_le_mul_of_nonneg_right h₀.le (mul_nonneg hd.le (sub_nonneg.mpr hs)),
      mul_le_mul_of_nonneg_left (show W k y ≤ W k x from hmin hx) hm]
  subst x
  by_contra h
  exact (ho u hu v hv h (le_trans (hmax hv) (hmin hu))).1.not_ge
    (ho v hv u hu (Ne.symm h) (le_trans (hmax hu) (hmin hv))).1.le

end LeanTheory.CRN.Design.Critical
