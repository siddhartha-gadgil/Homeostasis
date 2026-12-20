/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZOmpR
public import LeanTheory.Theory.CRN.Persistence

/-!
# Boundary behaviour and global convergence for the EnvZ–OmpR model

Species `x₀..x₇ = (a, z, t, p, r, c, y, h)`; paper rate `κᵢ` is `k (i-1)`. Pools
`E_x = a+z+t+p+c+h`, `I_x = r+c+y+h`; `Y = envzACRValue k`; `P₀ = (0,0,0,E,0,0,I,0)`.
Trajectories are hypotheses (`MassActionTrajectory`, `GrowthTrajectory`), never existence claims.

* `drift` (Theorem 1): `Σᵢ wᵢ fᵢ(x) = κ₉ β a (y − Y)` for
  `W = (1+α) a + z + θ t + c + (1+α+β) h + r`.
* `envz_nonneg`, `growth_nonneg` (Prop 9.1, invariance): the closed nonnegative orthant is
  forward invariant (general lemma `IsTrajectory.nonneg` for `C¹` quasi-positive fields).
* `eq_P0_of_isSiphon`, `omegaLimit_isPos_or_eq_P0` (Theorem 2, Prop 9.1 for `m = 0`).
* `omegaLimit_isPos_of_lt` (Theorem 4, Prop 9.3 for `I > Y`).
* `tendsto_P0_of_le` (Theorem 3, Prop 9.3 for `I ≤ Y`).
* `growth_omegaLimit_isPos` (Theorem 5, Prop 9.1 for `m > 0`).

No ω-limit invariance is used: every dynamical step is a bounded-speed visiting argument
(`stays_near`) or a first-exit argument (`ge_of_deriv_nonneg_below`).
-/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.EnvZBoundary

open ReactionNetwork Filter Topology Set

/-! ### General tools: trajectories of a continuous field and their ω-limit points -/

section General

variable {ι : Type*} [Fintype ι]

/-- `x` solves `ẋ = G(x)` on `[0, ∞)` (derivatives within `[0, ∞)`), as in
`MassActionTrajectory`. A hypothesis, never an existence claim. -/
def IsTrajectory (G : (ι → ℝ) → ι → ℝ) (x : ℝ → ι → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt x (G (x t)) (Ici 0) t

/-- `q` is an ω-limit point of `x`: `x (t n) → q` along some `t n → ∞` (the notion used in
`isSiphon_zeroSet_of_omegaLimit`). -/
def IsOmegaLimit (x : ℝ → ι → ℝ) (q : ι → ℝ) : Prop :=
  ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (fun n => x (t n)) atTop (𝓝 q)

variable {G : (ι → ℝ) → ι → ℝ} {x : ℝ → ι → ℝ}

omit [Fintype ι] in
theorem IsTrajectory.continuousOn [Finite ι] (hx : IsTrajectory G x) :
    ContinuousOn x (Ici 0) := by
  have := Fintype.ofFinite ι
  exact fun t ht => (hx t ht).continuousWithinAt

omit [Fintype ι] in
theorem IsTrajectory.hasDerivAt [Finite ι] (hx : IsTrajectory G x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt x (G (x t)) t := by
  have := Fintype.ofFinite ι
  exact (hx t ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem hasDerivAt_dotProduct {w : ι → ℝ} {v : ι → ℝ} {t : ℝ} (h : HasDerivAt x v t) :
    HasDerivAt (fun s => w ⬝ᵥ x s) (w ⬝ᵥ v) t := by
  have hi := hasDerivAt_pi.mp h
  have := HasDerivAt.sum (u := Finset.univ) (fun i _ => (hi i).const_mul (w i))
  convert this using 1
  · funext s
    simp [dotProduct, Finset.sum_apply]
  · simp [dotProduct]

omit [Fintype ι] in
/-- A continuous function `φ` with `c ≤ φ (x t)` for all `t ≥ 0` has `c ≤ φ q` at ω-limits. -/
theorem IsOmegaLimit.ge {q : ι → ℝ} (hq : IsOmegaLimit x q) {φ : (ι → ℝ) → ℝ}
    (hφ : Continuous φ) {c : ℝ} (hc : ∀ t, 0 ≤ t → c ≤ φ (x t)) : c ≤ φ q := by
  obtain ⟨t, ht, hp⟩ := hq
  refine ge_of_tendsto ((hφ.tendsto q).comp hp) ?_
  filter_upwards [ht.eventually_ge_atTop 0] with n hn
  exact hc _ hn

omit [Fintype ι] in
theorem IsOmegaLimit.le {q : ι → ℝ} (hq : IsOmegaLimit x q) {φ : (ι → ℝ) → ℝ}
    (hφ : Continuous φ) {c : ℝ} (hc : ∀ t, 0 ≤ t → φ (x t) ≤ c) : φ q ≤ c := by
  have := hq.ge (φ := fun y => -φ y) hφ.neg (c := -c) (fun t ht => by linarith [hc t ht])
  linarith

omit [Fintype ι] in
theorem IsOmegaLimit.eq {q : ι → ℝ} (hq : IsOmegaLimit x q) {φ : (ι → ℝ) → ℝ}
    (hφ : Continuous φ) {c : ℝ} (hc : ∀ t, 0 ≤ t → φ (x t) = c) : φ q = c :=
  le_antisymm (hq.le hφ fun t ht => (hc t ht).le) (hq.ge hφ fun t ht => (hc t ht).ge)

omit [Fintype ι] in
theorem IsOmegaLimit.nonneg {q : ι → ℝ} (hq : IsOmegaLimit x q)
    (hnn : ∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i) (i : ι) : 0 ≤ q i :=
  hq.ge (φ := fun y => y i) (continuous_apply i) fun t ht => hnn t ht i

/-- A trajectory confined to a ball moves at bounded speed. -/
theorem exists_speed_bound (hG : Continuous G) {M : ℝ} (hM : ∀ t, 0 ≤ t → ‖x t‖ ≤ M) :
    ∃ L, 0 < L ∧ ∀ t, 0 ≤ t → ‖G (x t)‖ ≤ L := by
  obtain ⟨L, hL⟩ :=
    (isCompact_closedBall (0 : ι → ℝ) M).exists_bound_of_continuousOn hG.continuousOn
  refine ⟨max L 0 + 1, by positivity, fun t ht => ?_⟩
  have := hL _ (mem_closedBall_zero_iff.mpr (hM t ht))
  linarith [le_max_left L 0]

/-- **Bounded speed**: if `x t₀` is within `δ/2` of `q`, then `x` stays within `δ` of `q` on
the preceding interval of length `δ / (4L)`. -/
theorem stays_near (hx : IsTrajectory G x) {L : ℝ} (hL0 : 0 < L)
    (hL : ∀ t, 0 ≤ t → ‖G (x t)‖ ≤ L) {δ : ℝ} (hδ : 0 < δ) {q : ι → ℝ} {t₀ : ℝ}
    (ht₀ : δ / (4 * L) ≤ t₀) (hq : dist (x t₀) q < δ / 2) :
    ∀ s ∈ Icc (t₀ - δ / (4 * L)) t₀, dist (x s) q < δ := by
  set τ := δ / (4 * L) with hτ
  have hτ0 : 0 < τ := by positivity
  set a := t₀ - τ with ha
  have ha0 : 0 ≤ a := by linarith
  have hlip : ∀ s ∈ Icc a t₀, ‖x s - x a‖ ≤ L * (s - a) :=
    norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs => (hx s (ha0.trans hs.1)).mono (fun u hu => ha0.trans hu.1))
      (fun s hs => hL s (ha0.trans hs.1))
  intro s hs
  have h1 := hlip s hs
  have h2 := hlip t₀ ⟨by linarith, le_refl _⟩
  have : dist (x s) (x t₀) ≤ δ / 2 := by
    rw [dist_eq_norm]
    calc ‖x s - x t₀‖ = ‖(x s - x a) - (x t₀ - x a)‖ := by congr 1; abel
      _ ≤ ‖x s - x a‖ + ‖x t₀ - x a‖ := norm_sub_le _ _
      _ ≤ L * (s - a) + L * (t₀ - a) := add_le_add h1 h2
      _ ≤ L * τ + L * τ := by gcongr <;> linarith [hs.2]
      _ = δ / 2 := by rw [hτ]; field_simp; ring
  linarith [dist_triangle (x s) (x t₀) q]

/-- **Escape lemma** (the core of Angeli–De Leenheer–Sontag, for an arbitrary continuous field):
at an ω-limit point `q` of a bounded nonnegative trajectory, every species absent at `q` has
`G(q)_i ≤ 0`. -/
theorem field_nonpos_of_omegaLimit (hG : Continuous G) (hx : IsTrajectory G x)
    (hnn : ∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i) {M : ℝ} (hM : ∀ t, 0 ≤ t → ‖x t‖ ≤ M)
    {q : ι → ℝ} (hq : IsOmegaLimit x q) {i : ι} (hqi : q i = 0) : G q i ≤ 0 := by
  obtain ⟨t, ht, hp⟩ := hq
  by_contra hpos
  have hpos : 0 < G q i := not_le.mp hpos
  set c := G q i / 2 with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ y, dist y q < δ → c < G y i := by
    have hcont : Continuous fun y => G y i := (continuous_apply i).comp hG
    exact Metric.eventually_nhds_iff.mp
      (hcont.continuousAt.eventually (lt_mem_nhds (by linarith)))
  obtain ⟨L, hL0, hL⟩ := exists_speed_bound hG hM
  set τ := δ / (4 * L) with hτ
  have hτ0 : 0 < τ := by positivity
  have hci : Tendsto (fun n => x (t n) i) atTop (𝓝 0) := by
    rw [← hqi]; exact ((continuous_apply i).tendsto q).comp hp
  obtain ⟨n, hn1, hn2, hn3⟩ : ∃ n, τ ≤ t n ∧ dist (x (t n)) q < δ / 2 ∧ x (t n) i < c * τ := by
    have e1 := ht.eventually_ge_atTop τ
    have e2 := (Metric.tendsto_nhds.mp hp) (δ / 2) (by positivity)
    have e3 := hci.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < c * τ))
    exact (e1.and (e2.and e3)).exists
  have hnear := stays_near hx hL0 hL hδ hn1 hn2
  set a := t n - τ with ha
  have ha0 : 0 ≤ a := by linarith
  have hgrow : c * (t n - a) ≤ x (t n) i - x a i := by
    have hD : Convex ℝ (Icc a (t n)) := convex_Icc _ _
    refine hD.mul_sub_le_image_sub_of_le_deriv (f := fun s => x s i) ?_ ?_ ?_ a
      ⟨le_refl _, by linarith⟩ (t n) ⟨by linarith, le_refl _⟩ (by linarith)
    · exact ((continuous_apply i).comp_continuousOn hx.continuousOn).mono
        (fun s hs => ha0.trans hs.1)
    · intro s hs
      rw [interior_Icc] at hs
      have := (hasDerivAt_pi.mp (hx.hasDerivAt (show 0 < s by linarith [hs.1]))) i
      exact this.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have := (hasDerivAt_pi.mp (hx.hasDerivAt (show 0 < s by linarith [hs.1]))) i
      rw [this.deriv]
      exact (hball _ (hnear s ⟨hs.1.le, hs.2.le⟩)).le
  have hxa := hnn a ha0 i
  rw [show t n - a = τ by rw [ha]; ring] at hgrow
  linarith

/-- A bounded trajectory whose only ω-limit point is `q` converges to `q`. -/
theorem tendsto_of_omegaLimit_unique {M : ℝ} (hM : ∀ t, 0 ≤ t → ‖x t‖ ≤ M) {q : ι → ℝ}
    (huniq : ∀ p, IsOmegaLimit x p → p = q) : Tendsto x atTop (𝓝 q) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra h
  simp only [not_exists, not_forall, not_lt] at h
  choose s hs hd using fun n : ℕ => h (n : ℝ)
  have hs0 : ∀ n, 0 ≤ s n := fun n => (Nat.cast_nonneg n).trans (hs n)
  obtain ⟨p, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded (Metric.isBounded_closedBall
    (x := (0 : ι → ℝ)) (r := M)) (fun n => mem_closedBall_zero_iff.mpr (hM _ (hs0 n)))
  have hsT : Tendsto s atTop atTop :=
    tendsto_atTop_mono (fun n => hs n) tendsto_natCast_atTop_atTop
  have hp : IsOmegaLimit x p := ⟨s ∘ φ, hsT.comp hφ.tendsto_atTop, hlim⟩
  have hpq := huniq p hp
  subst hpq
  have hd' : Tendsto (fun n => dist (x (s (φ n))) p) atTop (𝓝 0) :=
    (tendsto_iff_dist_tendsto_zero.mp hlim)
  obtain ⟨n, hn⟩ := (hd'.eventually (gt_mem_nhds hε)).exists
  linarith [hd (φ n)]

omit [Fintype ι] in
/-- **First exit** (comparison): if `g` is continuous on `[0, ∞)`, differentiable on `(0, ∞)`,
nondecreasing wherever it lies below `m₀`, and `m₀ ≤ g 0`, then `m₀ ≤ g t` for all `t ≥ 0`. -/
theorem ge_of_deriv_nonneg_below {g g' : ℝ → ℝ} (hc : ContinuousOn g (Ici 0))
    (hd : ∀ s, 0 < s → HasDerivAt g (g' s) s) {m₀ : ℝ}
    (hbelow : ∀ s, 0 < s → g s < m₀ → 0 ≤ g' s) (h0 : m₀ ≤ g 0) :
    ∀ t, 0 ≤ t → m₀ ≤ g t := by
  intro t₁ ht₁
  by_contra hlt
  have hlt : g t₁ < m₀ := not_le.mp hlt
  set A : Set ℝ := Icc 0 t₁ ∩ g ⁻¹' Ici m₀ with hA
  have hAc : IsClosed A :=
    (hc.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, ht₁⟩, h0⟩
  have hbdd : BddAbove A := ⟨t₁, fun s hs => hs.1.2⟩
  set s₀ := sSup A
  have hs₀ : s₀ ∈ A := hAc.csSup_mem ⟨0, h0A⟩ hbdd
  have hs₀t : s₀ < t₁ := lt_of_le_of_ne hs₀.1.2 (fun h => by
    have := hs₀.2; rw [h] at this; exact absurd (this : m₀ ≤ g t₁) (not_le.mpr hlt))
  have hs₀0 : 0 ≤ s₀ := hs₀.1.1
  have hafter : ∀ s ∈ Ioc s₀ t₁, g s < m₀ := by
    intro s hs
    by_contra hge
    have : s ∈ A := ⟨⟨hs₀0.trans hs.1.le, hs.2⟩, not_lt.mp hge⟩
    exact absurd (le_csSup hbdd this) (not_le.mpr hs.1)
  have hmono : MonotoneOn g (Icc s₀ t₁) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc s₀ t₁)
      (hc.mono fun s hs => hs₀0.trans hs.1)
    · rw [interior_Icc]
      exact fun s hs =>
        (hd s (hs₀0.trans_lt hs.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hd s (hs₀0.trans_lt hs.1)).deriv]
      exact hbelow s (hs₀0.trans_lt hs.1) (hafter s ⟨hs.1, hs.2.le⟩)
  have := hmono ⟨le_rfl, hs₀t.le⟩ ⟨hs₀t.le, le_rfl⟩ hs₀t.le
  have := hs₀.2
  simp only [mem_preimage, mem_Ici] at this
  linarith

omit [Fintype ι] in
/-- At the first time a positive function touches zero, its derivative is `≤ 0`. -/
theorem deriv_nonpos_of_touch {φ : ℝ → ℝ} {d τ : ℝ} (hd : HasDerivAt φ d τ) (hτ : 0 < τ)
    (hpos : ∀ s ∈ Ioo 0 τ, 0 < φ s) (hτ0 : φ τ = 0) : d ≤ 0 := by
  have h1 : Tendsto (slope φ τ) (𝓝[<] τ) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono _ fun t (ht : t < τ) => ht.ne)
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT hτ] with t ht
  rw [slope_def_field, hτ0, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hpos t ht).le (by linarith [ht.2])

/-- **Invariance of the nonnegative orthant** for a `C¹` quasi-positive field (`G(y)ᵢ ≥ 0`
whenever `y ≥ 0` and `yᵢ = 0`): a trajectory starting in the closed orthant stays there.
Proof: first exit from `{xⱼ > −ε e^{λt}}` with `λ` above a Lipschitz constant, then `ε → 0`. -/
theorem IsTrajectory.nonneg (hG : ContDiff ℝ 1 G)
    (hqp : ∀ y : ι → ℝ, (∀ j, 0 ≤ y j) → ∀ i, y i = 0 → 0 ≤ G y i)
    (hx : IsTrajectory G x) (h0 : ∀ i, 0 ≤ x 0 i) : ∀ T, 0 ≤ T → ∀ i, 0 ≤ x T i := by
  intro T hT
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (hx.continuousOn.mono Icc_subset_Ici_self)
  obtain ⟨K, hK⟩ := (hG.contDiffOn (s := Metric.closedBall (0 : ι → ℝ) R)).exists_lipschitzOnWith
    one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  set lam : ℝ := K + 1 with hlam
  have hK0 : (0 : ℝ) ≤ K := K.2
  -- the positive part
  set xp : ℝ → ι → ℝ := fun s j => max (x s j) 0 with hxp
  have hxp_norm : ∀ s, ‖xp s‖ ≤ ‖x s‖ := fun s =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => by
      refine le_trans ?_ (norm_le_pi_norm (x s) j)
      simp only [hxp, Real.norm_eq_abs]
      rcases le_total (x s j) 0 with h | h
      · rw [max_eq_right h, abs_zero]; exact abs_nonneg _
      · rw [max_eq_left h]
  suffices key : ∀ ε > 0, ∀ s ∈ Icc 0 T, ∀ j, -ε * Real.exp (lam * s) < x s j by
    intro i
    by_contra hneg
    have hneg : x T i < 0 := not_le.mp hneg
    have hE := Real.exp_pos (lam * T)
    have := key (-x T i / (2 * Real.exp (lam * T))) (div_pos (by linarith) (by positivity)) T
      ⟨hT, le_rfl⟩ i
    have e : -(-x T i / (2 * Real.exp (lam * T))) * Real.exp (lam * T) = x T i / 2 := by
      field_simp
    rw [e] at this
    linarith
  intro ε hε
  by_contra hbad
  simp only [not_forall, not_lt] at hbad
  -- the first time some coordinate reaches `−ε e^{λt}`
  set φ : ι → ℝ → ℝ := fun j s => x s j + ε * Real.exp (lam * s) with hφ
  have hφc : ∀ j, ContinuousOn (φ j) (Icc 0 T) := fun j =>
    (((continuous_apply j).comp_continuousOn hx.continuousOn).mono Icc_subset_Ici_self).add
      (by fun_prop)
  set A : Set ℝ := ⋃ j, Icc 0 T ∩ φ j ⁻¹' Iic 0 with hA
  have hAc : IsClosed A := isClosed_iUnion_of_finite fun j =>
    (hφc j).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  obtain ⟨s₁, hs₁, j₁, hj₁⟩ := hbad
  have hs₁A : s₁ ∈ A := mem_iUnion.mpr ⟨j₁, hs₁, by
    simp only [mem_preimage, mem_Iic, hφ]; linarith⟩
  have hbdd : BddBelow A := ⟨0, fun s hs => by
    obtain ⟨j, hj⟩ := mem_iUnion.mp hs; exact hj.1.1⟩
  set τ := sInf A with hτdef
  have hτA : τ ∈ A := hAc.csInf_mem ⟨s₁, hs₁A⟩ hbdd
  obtain ⟨i, ⟨hτ0, hτT⟩, hτi⟩ := mem_iUnion.mp hτA
  simp only [mem_preimage, mem_Iic] at hτi
  have hbefore : ∀ s ∈ Ico 0 τ, ∀ j, 0 < φ j s := by
    intro s hs j
    by_contra hle
    have : s ∈ A := mem_iUnion.mpr ⟨j, ⟨hs.1, hs.2.le.trans hτT⟩, not_lt.mp hle⟩
    exact absurd (csInf_le hbdd this) (not_le.mpr hs.2)
  have hτpos : 0 < τ := by
    rcases hτ0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at hτi
      simp only [hφ, mul_zero, Real.exp_zero, mul_one] at hτi
      linarith [h0 i]
  -- at `τ` every `φ j` is still nonnegative, and `φ i τ = 0`
  have hat : ∀ j, 0 ≤ φ j τ := by
    intro j
    have hcw : ContinuousWithinAt (φ j) (Ico 0 τ) τ :=
      ((hφc j).continuousWithinAt ⟨hτ0, hτT⟩).mono fun s hs => ⟨hs.1, hs.2.le.trans hτT⟩
    have : (𝓝[Ico 0 τ] τ).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hτpos.ne]; exact ⟨hτ0, le_rfl⟩
    exact ge_of_tendsto hcw (eventually_nhdsWithin_of_forall fun s hs => (hbefore s hs j).le)
  have hφi : φ i τ = 0 := le_antisymm hτi (hat i)
  -- derivative of `φ i` at `τ`
  have hd : HasDerivAt (φ i) (G (x τ) i + ε * (Real.exp (lam * τ) * lam)) τ := by
    have h1 := (hasDerivAt_pi.mp (hx.hasDerivAt hτpos)) i
    have h2 : HasDerivAt (fun s => Real.exp (lam * s)) (Real.exp (lam * τ) * lam) τ := by
      simpa using ((hasDerivAt_id τ).const_mul lam).exp
    exact h1.add (h2.const_mul ε)
  have hdle := deriv_nonpos_of_touch hd hτpos
    (fun s hs => hbefore s ⟨hs.1.le, hs.2⟩ i) hφi
  -- but quasi-positivity and the Lipschitz bound force a positive derivative
  have hE := Real.exp_pos (lam * τ)
  have hxi : x τ i = -ε * Real.exp (lam * τ) := by simp only [hφ] at hφi; linarith
  have hqi : 0 ≤ G (xp τ) i := hqp _ (fun j => le_max_right _ _) i (by
    simp only [hxi]; exact max_eq_right (by nlinarith))
  have hmem : x τ ∈ Metric.closedBall (0 : ι → ℝ) R :=
    mem_closedBall_zero_iff.mpr (hR τ ⟨hτ0, hτT⟩)
  have hmemp : xp τ ∈ Metric.closedBall (0 : ι → ℝ) R :=
    mem_closedBall_zero_iff.mpr ((hxp_norm τ).trans (hR τ ⟨hτ0, hτT⟩))
  have hdist : dist (x τ) (xp τ) ≤ ε * Real.exp (lam * τ) := by
    refine (dist_pi_le_iff (by positivity)).mpr fun j => ?_
    have := hat j
    simp only [hφ] at this
    simp only [hxp, Real.dist_eq]
    rcases le_total (x τ j) 0 with h | h
    · rw [max_eq_right h, sub_zero, abs_of_nonpos h]; linarith
    · rw [max_eq_left h, sub_self, abs_zero]; positivity
  have hlip := hK.dist_le_mul _ hmem _ hmemp
  have hcomp : |G (x τ) i - G (xp τ) i| ≤ dist (G (x τ)) (G (xp τ)) := by
    rw [← Real.dist_eq]; exact dist_le_pi_dist _ _ i
  have hGi : -(K * (ε * Real.exp (lam * τ))) ≤ G (x τ) i := by
    have := (abs_le.mp (hcomp.trans hlip)).1
    have := mul_le_mul_of_nonneg_left hdist hK0
    linarith
  have : 0 < ε * Real.exp (lam * τ) := by positivity
  nlinarith

end General

/-! ### The EnvZ–OmpR model: pools, the boundary equilibrium, the weight `W` -/

/-- Mass-action trajectories are trajectories of the field. -/
theorem _root_.LeanTheory.CRN.ReactionNetwork.MassActionTrajectory.isTrajectory
    {ι C R : Type*} [Fintype ι] [Fintype R] {N : ReactionNetwork ι C R} {k : R → ℝ}
    {x : ℝ → ι → ℝ} (hx : N.MassActionTrajectory k x) :
    IsTrajectory (N.massActionField k) x := hx.hasDerivWithinAt

/-- **Angeli–De Leenheer–Sontag for nonnegative trajectories**: the zero set of every ω-limit
point of a bounded nonnegative mass-action trajectory is a siphon. (The repository version
`isSiphon_zeroSet_of_omegaLimit` assumes a positive initial state.) -/
theorem isSiphon_zeroSet_of_omegaLimit' {ι C R : Type*} [Fintype ι] [Fintype R]
    {N : ReactionNetwork ι C R} {k : R → ℝ} (hk : ∀ r, 0 < k r) {x : ℝ → ι → ℝ}
    (hx : N.MassActionTrajectory k x) (hnn : ∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i) {M : ℝ}
    (hM : ∀ t, 0 ≤ t → ‖x t‖ ≤ M) {q : ι → ℝ} (hq : IsOmegaLimit x q) :
    N.IsSiphon fun i => q i = 0 := by
  by_contra hns
  obtain ⟨i, hqi, hfi⟩ := N.massActionField_pos_of_not_isSiphon hk (hq.nonneg hnn) hns
  have := field_nonpos_of_omegaLimit (N.continuous_massActionField k) hx.isTrajectory hnn hM
    hq hqi
  linarith

variable {k : Fin 11 → ℝ} {E I : ℝ}

/-- Total EnvZ `E_x = a + z + t + p + c + h`. -/
def poolE (x : Fin 8 → ℝ) : ℝ := x 0 + x 1 + x 2 + x 3 + x 5 + x 7

/-- Total OmpR `I_x = r + c + y + h`. -/
def poolI (x : Fin 8 → ℝ) : ℝ := x 4 + x 5 + x 6 + x 7

/-- The boundary equilibrium `P₀ = (0, 0, 0, E, 0, 0, I, 0)`. -/
def P0 (E I : ℝ) : Fin 8 → ℝ := ![0, 0, 0, E, 0, 0, I, 0]

theorem continuous_poolE : Continuous poolE := by unfold poolE; fun_prop
theorem continuous_poolI : Continuous poolI := by unfold poolI; fun_prop

theorem isConservationLaw_poolE : envzNet.IsConservationLaw ![1, 1, 1, 1, 0, 1, 0, 1] :=
  isConservationLaw_of_forall _ fun r => by
    fin_cases r <;> simp [reactionVector, complexVec, envzNet, dotProduct, Fin.sum_univ_succ]

theorem isConservationLaw_poolI : envzNet.IsConservationLaw ![0, 0, 0, 0, 1, 1, 1, 1] :=
  isConservationLaw_of_forall _ fun r => by
    fin_cases r <;> simp [reactionVector, complexVec, envzNet, dotProduct, Fin.sum_univ_succ]

/-- The pools are conserved along mass-action trajectories. -/
theorem poolE_eq {x : ℝ → Fin 8 → ℝ} (hx : envzNet.MassActionTrajectory k x) {t : ℝ}
    (ht : 0 ≤ t) : poolE (x t) = poolE (x 0) := by
  have := hx.dotProduct_eq isConservationLaw_poolE ht
  simp only [dotProduct, Fin.sum_univ_succ] at this
  simp [poolE] at this ⊢
  linarith

theorem poolI_eq {x : ℝ → Fin 8 → ℝ} (hx : envzNet.MassActionTrajectory k x) {t : ℝ}
    (ht : 0 ≤ t) : poolI (x t) = poolI (x 0) := by
  have := hx.dotProduct_eq isConservationLaw_poolI ht
  simp only [dotProduct, Fin.sum_univ_succ] at this
  simp [poolI] at this ⊢
  linarith

/-- A nonnegative state with pools at most `(A, B)` has norm at most `A + B`. -/
theorem norm_le_of_pools_le {y : Fin 8 → ℝ} (hy : ∀ i, 0 ≤ y i) {A B : ℝ} (hE : poolE y ≤ A)
    (hI : poolI y ≤ B) : ‖y‖ ≤ A + B := by
  have h0 := hy 0; have h1 := hy 1; have h2 := hy 2; have h3 := hy 3
  have h4 := hy 4; have h5 := hy 5; have h6 := hy 6; have h7 := hy 7
  unfold poolE at hE; unfold poolI at hI
  refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hy i)]
  fin_cases i <;> simp <;> linarith

/-- A nonnegative state with pools `(E, I)` has norm at most `E + I`. -/
theorem norm_le_of_pools {y : Fin 8 → ℝ} (hy : ∀ i, 0 ≤ y i) (hE : poolE y = E)
    (hI : poolI y = I) : ‖y‖ ≤ E + I :=
  norm_le_of_pools_le hy hE.le hI.le

/-- The mass-action field is `C¹` (indeed polynomial). -/
theorem contDiff_massActionField {ι C R : Type*} [Fintype ι] [Fintype R]
    (N : ReactionNetwork ι C R) (k : R → ℝ) : ContDiff ℝ 1 (N.massActionField k) := by
  unfold massActionField rate monomial
  fun_prop

/-- Quasi-positivity of the EnvZ–OmpR field: at a nonnegative state with `xᵢ = 0`,
`fᵢ(x) ≥ 0`. -/
theorem envz_quasipos (hk : ∀ r, 0 < k r) (y : Fin 8 → ℝ) (hy : ∀ j, 0 ≤ y j) (i : Fin 8)
    (hi : y i = 0) : 0 ≤ envzNet.massActionField k y i := by
  have k0 := hk 0; have k1 := hk 1; have k2 := hk 2; have k3 := hk 3; have k4 := hk 4
  have k5 := hk 5; have k6 := hk 6; have k7 := hk 7; have k8 := hk 8; have k9 := hk 9
  have k10 := hk 10
  have y0 := hy 0; have y1 := hy 1; have y2 := hy 2; have y3 := hy 3; have y4 := hy 4
  have y5 := hy 5; have y6 := hy 6; have y7 := hy 7
  rw [envz_field]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul,
      Matrix.cons_val_zero, sub_nonneg, ge_iff_le, Fin.mk_one, Matrix.cons_val_one,
      Fin.reduceFinMk, Matrix.cons_val] at hi ⊢ <;>
    simp only [Fin.isValue, hi, mul_zero, zero_mul, neg_zero, zero_add, sub_zero, sub_self] <;>
    positivity

/-- **Prop 9.1, invariance (m = 0)**: a mass-action trajectory of EnvZ–OmpR starting in the
closed nonnegative orthant stays there. -/
theorem envz_nonneg (hk : ∀ r, 0 < k r) {x : ℝ → Fin 8 → ℝ}
    (hx : envzNet.MassActionTrajectory k x) (h0 : ∀ i, 0 ≤ x 0 i) :
    ∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i :=
  hx.isTrajectory.nonneg (contDiff_massActionField envzNet k) (envz_quasipos hk) h0

/-- `θ = κ₄ / (κ₄ + κ₅)`. -/
def thetaW (k : Fin 11 → ℝ) : ℝ := k 3 / (k 3 + k 4)
/-- `α = κ₃ (1 − θ) / κ₂`. -/
def alphaW (k : Fin 11 → ℝ) : ℝ := k 2 * (1 - thetaW k) / k 1
/-- `β = κ₁₁ / (κ₁₀ + κ₁₁)`. -/
def betaW (k : Fin 11 → ℝ) : ℝ := k 10 / (k 9 + k 10)

/-- The weights of `W = (1+α) a + z + θ t + r + c + (1+α+β) h`. -/
def wvec (k : Fin 11 → ℝ) : Fin 8 → ℝ :=
  ![1 + alphaW k, 1, thetaW k, 0, 1, 1, 0, 1 + alphaW k + betaW k]

/-- The weight function `W(x) = (1+α) a + z + θ t + c + (1+α+β) h + r`. -/
def W (k : Fin 11 → ℝ) (x : Fin 8 → ℝ) : ℝ := wvec k ⬝ᵥ x

theorem W_eq (k : Fin 11 → ℝ) (x : Fin 8 → ℝ) :
    W k x = (1 + alphaW k) * x 0 + x 1 + thetaW k * x 2 + x 5
      + (1 + alphaW k + betaW k) * x 7 + x 4 := by
  simp [W, wvec, dotProduct, Fin.sum_univ_succ]; ring

theorem continuous_W (k : Fin 11 → ℝ) : Continuous (W k) := by
  unfold W dotProduct; fun_prop

/-- **Theorem 1 (drift identity, m = 0)**: along the field,
`Σᵢ wᵢ fᵢ(x) = κ₉ β a (y − Y)`, with `Y = envzACRValue k`. -/
theorem drift (hk : ∀ r, 0 < k r) (x : Fin 8 → ℝ) :
    wvec k ⬝ᵥ envzNet.massActionField k x = k 8 * betaW k * x 0 * (x 6 - envzACRValue k) := by
  have := hk 0; have := hk 1; have := hk 2; have := hk 3; have := hk 4
  have := hk 8; have := hk 9; have := hk 10
  rw [envz_field]
  simp only [wvec, dotProduct, Fin.sum_univ_succ, alphaW, betaW, thetaW, envzACRValue]
  simp
  field_simp
  ring

/-! ### Theorem 2: boundary classification (m = 0) -/

/-- **Theorem 2, algebraic core**: a nonnegative state with pools `(E, I)`, `E, I > 0`, whose
zero set is a nonempty siphon, is the boundary equilibrium `P₀`. -/
theorem eq_P0_of_isSiphon {p : Fin 8 → ℝ} (hp : ∀ i, 0 ≤ p i) (hE0 : 0 < E) (hI0 : 0 < I)
    (hE : poolE p = E) (hI : poolI p = I) (hZ : envzNet.IsSiphon fun i => p i = 0)
    (hne : ∃ i, p i = 0) : p = P0 E I := by
  have S : ∀ (r : Fin 11) (i : Fin 8), p i = 0 → 0 < envzNet.complex (envzNet.tgt r) i →
      ∃ j, p j = 0 ∧ 0 < envzNet.complex (envzNet.src r) j := fun r i hi hpos =>
    hZ r ⟨i, hi, hpos⟩
  -- the siphon implications, one producing reaction at a time
  have a_z : p 0 = 0 → p 1 = 0 := fun h => by
    obtain ⟨j, hj, hj'⟩ := S 1 0 h (by simp [envzNet])
    fin_cases j <;> simp only [envzNet, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        Fin.zero_eta, Matrix.cons_val', Matrix.cons_val_fin_one, lt_self_iff_false, Fin.mk_one,
        Order.lt_one_iff, Fin.reduceFinMk, Matrix.cons_val] at hj' ⊢
    exact hj
  have a_h : p 0 = 0 → p 7 = 0 := fun h => by
    obtain ⟨j, hj, hj'⟩ := S 9 0 h (by simp [envzNet])
    fin_cases j <;> simp only [envzNet, Fin.isValue, Matrix.cons_val, Fin.zero_eta,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
        lt_self_iff_false, Fin.mk_one, Fin.reduceFinMk, Order.lt_one_iff] at hj' ⊢
    exact hj
  have z_a : p 1 = 0 → p 0 = 0 := fun h => by
    obtain ⟨j, hj, hj'⟩ := S 0 1 h (by simp [envzNet])
    fin_cases j <;> simp only [envzNet, Fin.isValue, Matrix.cons_val_zero, Fin.zero_eta,
        Matrix.cons_val', Matrix.cons_val_fin_one, Order.lt_one_iff, Fin.mk_one,
        Matrix.cons_val_one, lt_self_iff_false, Fin.reduceFinMk, Matrix.cons_val] at hj' ⊢
    exact hj
  have z_t : p 1 = 0 → p 2 = 0 := fun h => by
    obtain ⟨j, hj, hj'⟩ := S 3 1 h (by simp [envzNet])
    fin_cases j <;> simp only [envzNet, Fin.isValue, Matrix.cons_val, Fin.zero_eta,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
        lt_self_iff_false, Fin.mk_one, Fin.reduceFinMk, Order.lt_one_iff] at hj' ⊢
    exact hj
  have z_c : p 1 = 0 → p 5 = 0 := fun h => by
    obtain ⟨j, hj, hj'⟩ := S 7 1 h (by simp [envzNet])
    fin_cases j <;> simp only [envzNet, Fin.isValue, Matrix.cons_val, Fin.zero_eta,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
        lt_self_iff_false, Fin.mk_one, Fin.reduceFinMk, Order.lt_one_iff] at hj' ⊢
    exact hj
  have t_z : p 2 = 0 → p 1 = 0 := fun h => by
    obtain ⟨j, hj, hj'⟩ := S 2 2 h (by simp [envzNet])
    fin_cases j <;> simp only [envzNet, Fin.isValue, Matrix.cons_val, Fin.zero_eta,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
        lt_self_iff_false, Fin.mk_one, Order.lt_one_iff, Fin.reduceFinMk] at hj' ⊢
    exact hj
  have p_t : p 3 = 0 → p 2 = 0 := fun h => by
    obtain ⟨j, hj, hj'⟩ := S 4 3 h (by simp [envzNet])
    fin_cases j <;> simp only [envzNet, Fin.isValue, Matrix.cons_val, Fin.zero_eta,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
        lt_self_iff_false, Fin.mk_one, Fin.reduceFinMk, Order.lt_one_iff] at hj' ⊢
    exact hj
  have r_h : p 4 = 0 → p 7 = 0 := fun h => by
    obtain ⟨j, hj, hj'⟩ := S 10 4 h (by simp [envzNet])
    fin_cases j <;> simp only [envzNet, Fin.isValue, Matrix.cons_val, Fin.zero_eta,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
        lt_self_iff_false, Fin.mk_one, Fin.reduceFinMk, Order.lt_one_iff] at hj' ⊢
    exact hj
  have r_c : p 4 = 0 → p 5 = 0 := fun h => by
    obtain ⟨j, hj, hj'⟩ := S 6 4 h (by simp [envzNet])
    fin_cases j <;> simp only [envzNet, Fin.isValue, Matrix.cons_val, Fin.zero_eta,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
        lt_self_iff_false, Fin.mk_one, Fin.reduceFinMk, Order.lt_one_iff] at hj' ⊢
    exact hj
  have c_pr : p 5 = 0 → p 3 = 0 ∨ p 4 = 0 := fun h => by
    obtain ⟨j, hj, hj'⟩ := S 5 5 h (by simp [envzNet])
    fin_cases j <;> simp only [envzNet, Fin.isValue, Matrix.cons_val, Fin.zero_eta,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
        lt_self_iff_false, Fin.mk_one, Fin.reduceFinMk, Order.lt_one_iff] at hj' ⊢
    · exact Or.inl hj
    · exact Or.inr hj
  have y_c : p 6 = 0 → p 5 = 0 := fun h => by
    obtain ⟨j, hj, hj'⟩ := S 7 6 h (by simp [envzNet])
    fin_cases j <;> simp only [envzNet, Fin.isValue, Matrix.cons_val, Fin.zero_eta,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
        lt_self_iff_false, Fin.mk_one, Fin.reduceFinMk, Order.lt_one_iff] at hj' ⊢
    exact hj
  have h_ay : p 7 = 0 → p 0 = 0 ∨ p 6 = 0 := fun h => by
    obtain ⟨j, hj, hj'⟩ := S 8 7 h (by simp [envzNet])
    fin_cases j <;> simp only [envzNet, Fin.isValue, Matrix.cons_val, Fin.zero_eta,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
        Order.lt_one_iff, Fin.mk_one, lt_self_iff_false, Fin.reduceFinMk] at hj' ⊢
    · exact Or.inl hj
    · exact Or.inr hj
  unfold poolE at hE
  unfold poolI at hI
  have h0 := hp 0; have h1 := hp 1; have h2 := hp 2; have h3 := hp 3
  have h4 := hp 4; have h5 := hp 5; have h6 := hp 6; have h7 := hp 7
  -- if `z = 0` the state is `P₀`
  have hz : p 1 = 0 → p = P0 E I := by
    intro hz
    have ha := z_a hz; have ht := z_t hz; have hc := z_c hz; have hh := a_h ha
    have hpE : p 3 = E := by linarith
    have hr : p 4 = 0 := (c_pr hc).resolve_left (by linarith)
    have hy : p 6 = I := by linarith
    funext i
    fin_cases i <;> simp [P0, ha, hz, ht, hc, hh, hpE, hr, hy]
  -- if `r = 0` the state is `P₀`
  have hr : p 4 = 0 → p = P0 E I := by
    intro hr
    have hh := r_h hr; have hc := r_c hr
    rcases h_ay hh with ha | hy
    · exact hz (a_z ha)
    · exact absurd hI (by linarith)
  obtain ⟨i, hi⟩ := hne
  fin_cases i
  · exact hz (a_z hi)
  · exact hz hi
  · exact hz (t_z hi)
  · exact hz (t_z (p_t hi))
  · exact hr hi
  · rcases c_pr hi with h | h
    · exact hz (t_z (p_t h))
    · exact hr h
  · rcases c_pr (y_c hi) with h | h
    · exact hz (t_z (p_t h))
    · exact hr h
  · rcases h_ay hi with h | h
    · exact hz (a_z h)
    · rcases c_pr (y_c h) with h' | h'
      · exact hz (t_z (p_t h'))
      · exact hr h'

/-- Standing hypotheses for the closed (`m = 0`) system: a nonnegative mass-action trajectory
with pools `(E, I)`. -/
structure ClosedTraj (k : Fin 11 → ℝ) (E I : ℝ) (x : ℝ → Fin 8 → ℝ) : Prop where
  traj : envzNet.MassActionTrajectory k x
  nonneg0 : ∀ i, 0 ≤ x 0 i
  poolE0 : poolE (x 0) = E
  poolI0 : poolI (x 0) = I

namespace ClosedTraj

variable {x : ℝ → Fin 8 → ℝ} (hx : ClosedTraj k E I x)
include hx

theorem nonneg (hk : ∀ r, 0 < k r) : ∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i :=
  envz_nonneg hk hx.traj hx.nonneg0

theorem poolE_eq' {t : ℝ} (ht : 0 ≤ t) : poolE (x t) = E := by
  rw [poolE_eq hx.traj ht, hx.poolE0]

theorem poolI_eq' {t : ℝ} (ht : 0 ≤ t) : poolI (x t) = I := by
  rw [poolI_eq hx.traj ht, hx.poolI0]

theorem bounded (hk : ∀ r, 0 < k r) : ∀ t, 0 ≤ t → ‖x t‖ ≤ E + I := fun t ht =>
  norm_le_of_pools (hx.nonneg hk t ht) (hx.poolE_eq' ht) (hx.poolI_eq' ht)

end ClosedTraj

/-- **Theorem 2 (boundary classification, m = 0)**: for positive rate constants, every ω-limit
point of a nonnegative trajectory with pools `(E, I)`, `E, I > 0`, is positive or equals `P₀`. -/
theorem omegaLimit_isPos_or_eq_P0 (hk : ∀ r, 0 < k r) {x : ℝ → Fin 8 → ℝ}
    (hx : ClosedTraj k E I x) (hE0 : 0 < E) (hI0 : 0 < I) {q : Fin 8 → ℝ}
    (hq : IsOmegaLimit x q) : IsPos q ∨ q = P0 E I := by
  have hq0 := hq.nonneg (hx.nonneg hk)
  by_cases hpos : ∃ i, q i = 0
  · right
    exact eq_P0_of_isSiphon hq0 hE0 hI0
      (hq.eq continuous_poolE fun t ht => hx.poolE_eq' ht)
      (hq.eq continuous_poolI fun t ht => hx.poolI_eq' ht)
      (isSiphon_zeroSet_of_omegaLimit' hk hx.traj (hx.nonneg hk) (hx.bounded hk) hq) hpos
  · left
    intro i
    exact lt_of_le_of_ne (hq0 i) (fun h => hpos ⟨i, h.symm⟩)

/-! ### Properties of `W` -/

theorem thetaW_pos (hk : ∀ r, 0 < k r) : 0 < thetaW k := by
  have := hk 3; have := hk 4; unfold thetaW; positivity

theorem one_sub_thetaW_pos (hk : ∀ r, 0 < k r) : 0 < 1 - thetaW k := by
  have := hk 3; have := hk 4
  have : thetaW k < 1 := by unfold thetaW; rw [div_lt_one (by positivity)]; linarith
  linarith

theorem alphaW_pos (hk : ∀ r, 0 < k r) : 0 < alphaW k := by
  have := hk 1; have := hk 2; have := one_sub_thetaW_pos hk; unfold alphaW; positivity

theorem betaW_pos (hk : ∀ r, 0 < k r) : 0 < betaW k := by
  have := hk 9; have := hk 10; unfold betaW; positivity

theorem W_P0 (k : Fin 11 → ℝ) (E I : ℝ) : W k (P0 E I) = 0 := by
  rw [W_eq]; simp [P0]

/-- `W ≥ I − y` on nonnegative states with OmpR pool `I`. -/
theorem sub_le_W (hk : ∀ r, 0 < k r) {y : Fin 8 → ℝ} (hy : ∀ i, 0 ≤ y i) (hI : poolI y = I) :
    I - y 6 ≤ W k y := by
  have := alphaW_pos hk; have := betaW_pos hk; have := thetaW_pos hk
  have h0 := hy 0; have h1 := hy 1; have h2 := hy 2; have h7 := hy 7
  rw [W_eq]; unfold poolI at hI
  nlinarith [mul_nonneg this.le h2, mul_nonneg (by linarith : (0:ℝ) ≤ 1 + alphaW k) h0,
    mul_nonneg (by linarith : (0:ℝ) ≤ alphaW k + betaW k) h7]

/-- `W > 0` on nonnegative states with pools `(E, I)` other than `P₀`. -/
theorem W_pos_of_ne (hk : ∀ r, 0 < k r) {y : Fin 8 → ℝ} (hy : ∀ i, 0 ≤ y i)
    (hE : poolE y = E) (hI : poolI y = I) (hne : y ≠ P0 E I) : 0 < W k y := by
  have hα := alphaW_pos hk; have hβ := betaW_pos hk; have hθ := thetaW_pos hk
  have h0 := hy 0; have h1 := hy 1; have h2 := hy 2; have h4 := hy 4; have h5 := hy 5
  have h7 := hy 7
  have t0 := mul_nonneg (by linarith : (0:ℝ) ≤ 1 + alphaW k) h0
  have t2 := mul_nonneg hθ.le h2
  have t7 := mul_nonneg (by linarith : (0:ℝ) ≤ 1 + alphaW k + betaW k) h7
  rw [W_eq]
  by_contra hle
  have hle : (1 + alphaW k) * y 0 + y 1 + thetaW k * y 2 + y 5
      + (1 + alphaW k + betaW k) * y 7 + y 4 ≤ 0 := not_lt.mp hle
  have e0 : (1 + alphaW k) * y 0 = 0 := by linarith
  have e2 : thetaW k * y 2 = 0 := by linarith
  have e7 : (1 + alphaW k + betaW k) * y 7 = 0 := by linarith
  have z0 : y 0 = 0 := (mul_eq_zero.mp e0).resolve_left (by linarith)
  have z2 : y 2 = 0 := (mul_eq_zero.mp e2).resolve_left hθ.ne'
  have z7 : y 7 = 0 := (mul_eq_zero.mp e7).resolve_left (by linarith)
  have z1 : y 1 = 0 := by linarith
  have z4 : y 4 = 0 := by linarith
  have z5 : y 5 = 0 := by linarith
  unfold poolE at hE; unfold poolI at hI
  have z3 : y 3 = E := by linarith
  have z6 : y 6 = I := by linarith
  apply hne
  funext i
  fin_cases i <;> simp [P0, z0, z1, z2, z3, z4, z5, z6, z7]

/-- The drift `D(x) = κ₉ β a (y − Y)`. -/
def driftW (k : Fin 11 → ℝ) (y : Fin 8 → ℝ) : ℝ :=
  k 8 * betaW k * y 0 * (y 6 - envzACRValue k)

theorem continuous_driftW (k : Fin 11 → ℝ) : Continuous (driftW k) := by
  unfold driftW; fun_prop

/-- `W` along a trajectory has derivative `D(x(t))`. -/
theorem hasDerivAt_W (hk : ∀ r, 0 < k r) {x : ℝ → Fin 8 → ℝ}
    (hx : envzNet.MassActionTrajectory k x) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t => W k (x t)) (driftW k (x s)) s := by
  have := hasDerivAt_dotProduct (w := wvec k) (hx.isTrajectory.hasDerivAt hs)
  rw [drift hk] at this
  exact this

theorem continuousOn_W {x : ℝ → Fin 8 → ℝ} (hx : envzNet.MassActionTrajectory k x) :
    ContinuousOn (fun t => W k (x t)) (Ici 0) :=
  (continuous_W k).comp_continuousOn hx.isTrajectory.continuousOn

/-! ### Theorem 4: persistence above the ACR value -/

/-- **Theorem 4 (closed-system persistence, `I > Y`)**: for positive rate constants and
`E, I > 0` with `I > Y`, every ω-limit point of a nonnegative trajectory with pools `(E, I)` that
does not start at `P₀` is positive. -/
theorem omegaLimit_isPos_of_lt (hk : ∀ r, 0 < k r) {x : ℝ → Fin 8 → ℝ}
    (hx : ClosedTraj k E I x) (hE0 : 0 < E) (hI0 : 0 < I) (hIY : envzACRValue k < I)
    (hstart : x 0 ≠ P0 E I) {q : Fin 8 → ℝ} (hq : IsOmegaLimit x q) : IsPos q := by
  set Y := envzACRValue k with hY
  set m₀ := min (W k (x 0)) ((I - Y) / 2) with hm₀
  have hW0 : 0 < W k (x 0) :=
    W_pos_of_ne hk ((hx.nonneg hk) 0 le_rfl) hx.poolE0 hx.poolI0 hstart
  have hm₀0 : 0 < m₀ := lt_min hW0 (by linarith)
  have hlow : ∀ t, 0 ≤ t → m₀ ≤ W k (x t) := by
    refine ge_of_deriv_nonneg_below (continuousOn_W hx.traj)
      (fun s hs => hasDerivAt_W hk hx.traj hs) (fun s hs hlt => ?_) (min_le_left _ _)
    have h1 := sub_le_W hk ((hx.nonneg hk) s hs.le) (hx.poolI_eq' hs.le)
    have h2 : m₀ ≤ (I - Y) / 2 := min_le_right _ _
    have h6 : Y ≤ x s 6 := by linarith
    have := hk 8; have := betaW_pos hk; have := (hx.nonneg hk) s hs.le 0
    unfold driftW
    apply mul_nonneg (by positivity) (by linarith)
  have hWq : m₀ ≤ W k q := hq.ge (continuous_W k) hlow
  rcases omegaLimit_isPos_or_eq_P0 hk hx hE0 hI0 hq with h | h
  · exact h
  · rw [h, W_P0] at hWq; linarith

/-! ### Theorem 3: convergence to `P₀` at or below the ACR value -/

/-- **Theorem 3 (closed-system convergence, `I ≤ Y`)**: for positive rate constants and
`E, I > 0` with `I ≤ Y`, every nonnegative trajectory with pools `(E, I)` converges to `P₀`. -/
theorem tendsto_P0_of_le (hk : ∀ r, 0 < k r) {x : ℝ → Fin 8 → ℝ}
    (hx : ClosedTraj k E I x) (hE0 : 0 < E) (hI0 : 0 < I) (hIY : I ≤ envzACRValue k) :
    Tendsto x atTop (𝓝 (P0 E I)) := by
  set Y := envzACRValue k with hY
  set g : ℝ → ℝ := fun s => W k (x s) with hg
  have hβ := betaW_pos hk
  have hk8 := hk 8
  have hDle : ∀ s, 0 ≤ s → driftW k (x s) ≤ 0 := by
    intro s hs
    have hnn := (hx.nonneg hk) s hs
    have hI := hx.poolI_eq' hs
    unfold poolI at hI
    have : x s 6 ≤ Y := by linarith [hnn 4, hnn 5, hnn 7]
    unfold driftW
    exact mul_nonpos_of_nonneg_of_nonpos (by have := hnn 0; positivity) (by linarith)
  have hanti : AntitoneOn g (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) (continuousOn_W hx.traj)
    · rw [interior_Ici]
      exact fun s hs => (hasDerivAt_W hk hx.traj hs).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro s hs
      rw [(hasDerivAt_W hk hx.traj hs).deriv]
      exact hDle s (le_of_lt hs)
  have hg0 : ∀ s, 0 ≤ s → 0 ≤ g s := by
    intro s hs
    have := sub_le_W hk ((hx.nonneg hk) s hs) (hx.poolI_eq' hs)
    have h1 := hx.poolI_eq' hs
    unfold poolI at h1
    have := (hx.nonneg hk) s hs
    linarith [this 4, this 5, this 7]
  refine tendsto_of_omegaLimit_unique (hx.bounded hk) fun q hq => ?_
  rcases omegaLimit_isPos_or_eq_P0 hk hx hE0 hI0 hq with hpos | h
  swap
  · exact h
  exfalso
  -- a positive ω-limit point has strictly negative drift
  have hIq : poolI q = I := hq.eq continuous_poolI fun t ht => hx.poolI_eq' ht
  unfold poolI at hIq
  have hq6 : q 6 < Y := by linarith [hpos 4, hpos 5, hpos 7]
  have hDq : driftW k q < 0 := by
    unfold driftW
    exact mul_neg_of_pos_of_neg (by have := hpos 0; positivity) (by linarith)
  set c := -driftW k q / 2 with hc
  have hc0 : 0 < c := by linarith
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ y, dist y q < δ → driftW k y < -c :=
    Metric.eventually_nhds_iff.mp
      ((continuous_driftW k).continuousAt.eventually (gt_mem_nhds (by linarith)))
  obtain ⟨L, hL0, hL⟩ := exists_speed_bound (envzNet.continuous_massActionField k) (hx.bounded hk)
  set τ := δ / (4 * L) with hτ
  have hτ0 : 0 < τ := by positivity
  -- `W` is within `cτ` of its infimum after some time `s₁`
  set m := sInf (g '' Ici 0) with hm
  have hbdd : BddBelow (g '' Ici 0) := ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact hg0 s hs⟩
  have hne : (g '' Ici 0).Nonempty := ⟨g 0, 0, Set.self_mem_Ici, rfl⟩
  obtain ⟨_, ⟨s₁, hs₁, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt hne (show m < m + c * τ by nlinarith)
  have hs₁0 : (0 : ℝ) ≤ s₁ := hs₁
  have hmle : ∀ s, 0 ≤ s → m ≤ g s := fun s hs => csInf_le hbdd ⟨s, hs, rfl⟩
  -- a late visit near `q`
  obtain ⟨t, ht, hp⟩ := hq
  obtain ⟨n, hn1, hn2⟩ : ∃ n, s₁ + τ ≤ t n ∧ dist (x (t n)) q < δ / 2 := by
    have e1 := ht.eventually_ge_atTop (s₁ + τ)
    have e2 := (Metric.tendsto_nhds.mp hp) (δ / 2) (by positivity)
    exact (e1.and e2).exists
  have hnear := stays_near hx.traj.isTrajectory hL0 hL hδ (by linarith) hn2
  set a := t n - τ with ha
  have ha0 : 0 ≤ a := by linarith
  have hdrop : g (t n) - g a ≤ -c * (t n - a) := by
    refine (convex_Icc a (t n)).image_sub_le_mul_sub_of_deriv_le (f := g)
      ((continuousOn_W hx.traj).mono fun s hs => ha0.trans hs.1) ?_ ?_ a
      ⟨le_rfl, by linarith⟩ (t n) ⟨by linarith, le_rfl⟩ (by linarith)
    · rw [interior_Icc]
      exact fun s hs => (hasDerivAt_W hk hx.traj (ha0.trans_lt hs.1)).differentiableAt
        |>.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hasDerivAt_W hk hx.traj (ha0.trans_lt hs.1)).deriv]
      exact (hball _ (hnear s ⟨hs.1.le, hs.2.le⟩)).le
  have hmono : g a ≤ g s₁ := hanti hs₁0 ha0 (by linarith)
  have hm1 := hmle (t n) (by linarith)
  rw [show t n - a = τ by rw [ha]; ring] at hdrop
  linarith

/-! ### Theorem 5: the growth system (`m > 0`) -/

/-- The growth field `ẋ = f_k(x) + m ((0, E, 0, 0, I, 0, 0, 0) − x)` (as in
`EnvZGrowth.Steady`). -/
def growthField (k : Fin 11 → ℝ) (m E I : ℝ) (x : Fin 8 → ℝ) : Fin 8 → ℝ :=
  envzNet.massActionField k x + m • (![0, E, 0, 0, I, 0, 0, 0] - x)

theorem continuous_growthField (k : Fin 11 → ℝ) (m E I : ℝ) :
    Continuous (growthField k m E I) := by
  unfold growthField
  exact (envzNet.continuous_massActionField k).add (by fun_prop)

/-- A trajectory of the growth system on `[0, ∞)` (a hypothesis, as `MassActionTrajectory`). -/
def GrowthTrajectory (k : Fin 11 → ℝ) (m E I : ℝ) (x : ℝ → Fin 8 → ℝ) : Prop :=
  IsTrajectory (growthField k m E I) x

theorem growthField_apply (k : Fin 11 → ℝ) (m E I : ℝ) (x : Fin 8 → ℝ) :
    growthField k m E I x =
      ![-k 0 * x 0 + k 9 * x 7 + k 10 * x 7 + k 1 * x 1 - k 8 * x 0 * x 6 + m * (0 - x 0),
        k 0 * x 0 - k 1 * x 1 - k 2 * x 1 + k 3 * x 2 + k 7 * x 5 + m * (E - x 1),
        k 2 * x 1 - k 3 * x 2 - k 4 * x 2 + m * (0 - x 2),
        k 4 * x 2 - k 5 * x 3 * x 4 + k 6 * x 5 + m * (0 - x 3),
        k 10 * x 7 - k 5 * x 3 * x 4 + k 6 * x 5 + m * (I - x 4),
        k 5 * x 3 * x 4 - k 6 * x 5 - k 7 * x 5 + m * (0 - x 5),
        k 9 * x 7 + k 7 * x 5 - k 8 * x 0 * x 6 + m * (0 - x 6),
        -k 9 * x 7 - k 10 * x 7 + k 8 * x 0 * x 6 + m * (0 - x 7)] := by
  unfold growthField
  rw [envz_field]
  funext i
  fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail]

theorem contDiff_growthField (k : Fin 11 → ℝ) (m E I : ℝ) :
    ContDiff ℝ 1 (growthField k m E I) := by
  unfold growthField
  exact (contDiff_massActionField envzNet k).add (by fun_prop)

/-- Quasi-positivity of the growth field (`m ≥ 0`, `E, I ≥ 0`). -/
theorem growth_quasipos (hk : ∀ r, 0 < k r) {m : ℝ} (hm : 0 ≤ m) (hE0 : 0 ≤ E) (hI0 : 0 ≤ I)
    (y : Fin 8 → ℝ) (hy : ∀ j, 0 ≤ y j) (i : Fin 8) (hi : y i = 0) :
    0 ≤ growthField k m E I y i := by
  have k0 := hk 0; have k1 := hk 1; have k2 := hk 2; have k3 := hk 3; have k4 := hk 4
  have k5 := hk 5; have k6 := hk 6; have k7 := hk 7; have k8 := hk 8; have k9 := hk 9
  have k10 := hk 10
  have y0 := hy 0; have y1 := hy 1; have y2 := hy 2; have y3 := hy 3; have y4 := hy 4
  have y5 := hy 5; have y6 := hy 6; have y7 := hy 7
  rw [growthField_apply]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul,
      zero_sub, mul_neg, Matrix.cons_val_zero, le_add_neg_iff_add_le, zero_add, ge_iff_le,
      Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] at hi ⊢ <;>
    simp only [Fin.isValue, hi, mul_zero, neg_zero, zero_add, zero_mul, sub_zero, sub_self] <;>
    positivity

/-- **Prop 9.1, invariance (m ≥ 0)**: growth trajectories starting in the closed nonnegative
orthant stay there. -/
theorem growth_nonneg (hk : ∀ r, 0 < k r) {m : ℝ} (hm : 0 ≤ m) (hE0 : 0 ≤ E) (hI0 : 0 ≤ I)
    {x : ℝ → Fin 8 → ℝ} (hx : GrowthTrajectory k m E I x) (h0 : ∀ i, 0 ≤ x 0 i) :
    ∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i :=
  IsTrajectory.nonneg (contDiff_growthField k m E I) (growth_quasipos hk hm hE0 hI0) hx h0

/-- Along the growth system, `Ė_x = m (E − E_x)` and `İ_x = m (I − I_x)`. -/
theorem growth_hasDerivAt_pools {m : ℝ} {x : ℝ → Fin 8 → ℝ} (hx : GrowthTrajectory k m E I x)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t => poolE (x t)) (m * (E - poolE (x s))) s ∧
      HasDerivAt (fun t => poolI (x t)) (m * (I - poolI (x s))) s := by
  have hd := IsTrajectory.hasDerivAt hx hs
  constructor
  · have := hasDerivAt_dotProduct (w := ![1, 1, 1, 1, 0, 1, 0, 1]) hd
    convert this using 1
    · funext t; simp [poolE, dotProduct, Fin.sum_univ_succ]; ring
    · rw [growthField_apply]; simp [poolE, dotProduct, Fin.sum_univ_succ]; ring
  · have := hasDerivAt_dotProduct (w := ![0, 0, 0, 0, 1, 1, 1, 1]) hd
    convert this using 1
    · funext t; simp [poolI, dotProduct, Fin.sum_univ_succ]; ring
    · rw [growthField_apply]; simp [poolI, dotProduct, Fin.sum_univ_succ]; ring

/-- A pool relaxing as `ġ = m (c − g)` stays below `max c (g 0)`. -/
theorem le_max_of_relax {m c : ℝ} (hm : 0 < m) {g : ℝ → ℝ} (hc : ContinuousOn g (Ici 0))
    (hd : ∀ s, 0 < s → HasDerivAt g (m * (c - g s)) s) : ∀ t, 0 ≤ t → g t ≤ max c (g 0) := by
  intro t ht
  have := ge_of_deriv_nonneg_below (g := fun s => -g s) (g' := fun s => -(m * (c - g s)))
    hc.neg (fun s hs => (hd s hs).neg) (m₀ := -max c (g 0))
    (fun s hs hlt => by
      have : c < g s := by linarith [le_max_left c (g 0)]
      have : 0 < m * (g s - c) := mul_pos hm (by linarith)
      linarith)
    (by linarith [le_max_right c (g 0)]) t ht
  linarith

/-- Growth trajectories starting in the nonnegative orthant are bounded. -/
theorem growth_bounded (hk : ∀ r, 0 < k r) {m : ℝ} (hm : 0 < m) (hE0 : 0 ≤ E) (hI0 : 0 ≤ I)
    {x : ℝ → Fin 8 → ℝ} (hx : GrowthTrajectory k m E I x) (h0 : ∀ i, 0 ≤ x 0 i) :
    ∀ t, 0 ≤ t → ‖x t‖ ≤ max E (poolE (x 0)) + max I (poolI (x 0)) := by
  intro t ht
  have hc := IsTrajectory.continuousOn hx
  refine norm_le_of_pools_le (growth_nonneg hk hm.le hE0 hI0 hx h0 t ht) ?_ ?_
  · exact le_max_of_relax hm (g := fun t => poolE (x t)) (continuous_poolE.comp_continuousOn hc)
      (fun s hs => (growth_hasDerivAt_pools hx hs).1) t ht
  · exact le_max_of_relax hm (g := fun t => poolI (x t)) (continuous_poolI.comp_continuousOn hc)
      (fun s hs => (growth_hasDerivAt_pools hx hs).2) t ht

/-- **Theorem 5 (growth, `m > 0`)**: for positive rate constants, `m > 0` and `E, I > 0`, every
ω-limit point of a growth trajectory starting in the closed nonnegative orthant is positive. -/
theorem growth_omegaLimit_isPos (hk : ∀ r, 0 < k r) {m : ℝ} (hm : 0 < m) (hE0 : 0 < E)
    (hI0 : 0 < I) {x : ℝ → Fin 8 → ℝ} (hx : GrowthTrajectory k m E I x)
    (h0 : ∀ i, 0 ≤ x 0 i) {q : Fin 8 → ℝ} (hq : IsOmegaLimit x q) : IsPos q := by
  have hnn := growth_nonneg hk hm.le hE0.le hI0.le hx h0
  have hM := growth_bounded hk hm hE0.le hI0.le hx h0
  have hq0 := hq.nonneg hnn
  have hG : ∀ i, q i = 0 → growthField k m E I q i ≤ 0 := fun i hi =>
    field_nonpos_of_omegaLimit (continuous_growthField k m E I) hx hnn hM hq hi
  have pos : ∀ i, (q i = 0 → 0 < growthField k m E I q i) → 0 < q i := fun i h =>
    lt_of_le_of_ne (hq0 i) fun h' => absurd (hG i h'.symm) (not_le.mpr (h h'.symm))
  have k0 := hk 0; have k1 := hk 1; have k2 := hk 2; have k3 := hk 3; have k4 := hk 4
  have k5 := hk 5; have k6 := hk 6; have k7 := hk 7; have k8 := hk 8; have k9 := hk 9
  have k10 := hk 10
  have q0 := hq0 0; have q1 := hq0 1; have q2 := hq0 2; have q3 := hq0 3; have q4 := hq0 4
  have q5 := hq0 5; have q6 := hq0 6; have q7 := hq0 7
  have hz : 0 < q 1 := pos 1 fun h => by
    rw [growthField_apply]; simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, neg_mul,
        h, mul_zero, add_zero, zero_sub, mul_neg, sub_zero, Matrix.cons_val_one,
        Matrix.cons_val_zero]; positivity
  have hr : 0 < q 4 := pos 4 fun h => by
    rw [growthField_apply]; simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, neg_mul,
        zero_sub, mul_neg, h, mul_zero, sub_zero, Matrix.cons_val]; positivity
  have ha : 0 < q 0 := pos 0 fun h => by
    rw [growthField_apply]; simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, h,
        mul_zero, zero_add, zero_mul, sub_zero, sub_self, add_zero, zero_sub, mul_neg, neg_mul,
        Matrix.cons_val_zero]; positivity
  have ht : 0 < q 2 := pos 2 fun h => by
    rw [growthField_apply]; simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, neg_mul,
        zero_sub, mul_neg, h, mul_zero, add_zero, sub_zero, sub_self, Matrix.cons_val]; positivity
  have hp : 0 < q 3 := pos 3 fun h => by
    rw [growthField_apply]; simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, neg_mul,
        zero_sub, mul_neg, h, mul_zero, zero_mul, sub_zero, sub_self, add_zero,
        Matrix.cons_val]; positivity
  have hc : 0 < q 5 := pos 5 fun h => by
    rw [growthField_apply]; simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, neg_mul,
        zero_sub, mul_neg, h, mul_zero, add_zero, sub_zero, sub_self, Matrix.cons_val]; positivity
  have hy : 0 < q 6 := pos 6 fun h => by
    rw [growthField_apply]; simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, neg_mul,
        h, mul_zero, sub_zero, zero_sub, mul_neg, sub_self, add_zero, Matrix.cons_val]; positivity
  have hh : 0 < q 7 := pos 7 fun h => by
    rw [growthField_apply]; simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, neg_mul,
        h, mul_zero, add_zero, zero_sub, mul_neg, zero_add, sub_self, Matrix.cons_val]; positivity
  intro i
  fin_cases i
  exacts [ha, hz, ht, hp, hr, hc, hy, hh]

end LeanTheory.CRN.Design.EnvZBoundary

