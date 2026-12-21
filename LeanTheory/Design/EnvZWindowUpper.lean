/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZTracePairing
public import LeanTheory.Design.EnvZBoundary
public import LeanTheory.Design.EnvZExclusion

/-! # Uniform nonlinear estimates with endpoint costs -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Phase
open MeasureTheory Set

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- A shared majorant gives a quadratic bound with one fixed trace cost. -/
theorem pairing_window
    (x f g dx df P : Y → ℝ) (L M : ℝ) (hl : 0 ≤ L) (hm : 0 ≤ M)
    (hx : Continuous x) (hf : Continuous f) (hg : Continuous g)
    (hdx : Continuous dx) (hdf : Continuous df) (hP : Continuous P)
    (ht : Tracks x f L (fun z => L * P z)) (hu : Tracks x g M (fun z => M * P z))
    (h₁ : ∀ z, |dx z| ≤ P z) (h₂ : ∀ z, |df z| ≤ P z) :
    ∃ B : ℝ, ∀ (γ : C(ℝ, Y)) (l h : ℝ), l ≤ h →
    (∀ t ∈ Ioo l h, HasDerivAt (fun s => x (γ s)) (dx (γ t)) t) →
    (∀ t ∈ Ioo l h, HasDerivAt (fun s => f (γ s)) (df (γ t)) t) →
    let ν := occupation γ l h
    (∫ z, df z * g z ∂ν) ≤ M * (1 + L) * (∫ z, P z ^ 2 ∂ν) + B := by
  obtain ⟨B,H⟩ := tracked_window x f g dx df _ _ L M hl hm hx hf hg hdx hdf
    (by fun_prop) (by fun_prop) ht hu
  refine ⟨B, ?_⟩
  intro γ l h hlh hx' hf' ν
  refine ((le_abs_self _).trans (H γ l h hlh hx' hf')).trans (add_le_add ?_ le_rfl)
  rw [← integral_const_mul]
  apply integral_mono
  · exact (show Continuous _ by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (show Continuous _ by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  intro z
  have hz := (abs_nonneg _).trans (h₁ z)
  change |df z| * (M * P z) + L * P z * M * |dx z| ≤ M * (1 + L) * P z ^ 2
  linarith only [mul_le_mul_of_nonneg_right (h₂ z) (mul_nonneg hm hz),
    mul_le_mul_of_nonneg_left (h₁ z) (mul_nonneg (mul_nonneg hl hz) hm)]

/-- Both caps can be used on every finite path with a common additive error. -/
theorem nonlinear_window [Nonempty Y]
    (x z d a j dx dz dd da P : Y → ℝ) (A k B K C m E N J L : ℝ)
    (ha : 0 < A) (hk : 0 < k) (hb : 0 < B) (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hE : 0 < E) (hN : 0 < N) (hJ : 0 < J) (hl : 0 ≤ L)
    (cx : Continuous x) (cz : Continuous z) (cd : Continuous d) (ca : Continuous a)
    (cdx : Continuous dx) (cdz : Continuous dz) (cdd : Continuous dd)
    (cda : Continuous da) (cP : Continuous P)
    (hx : ∀ y, 0 ≤ x y) (hz : ∀ y, z y ≤ E) (hpos : ∀ y, 0 < a y)
    (hn : ∀ y, A * a y ≤ N) (he : ∀ y, dx y = B * z y - m * x y - A * a y)
    (hj : ∀ y, J ≤ j y) (hsrc : ∀ y, j y = B * z y + K * x y)
    (hbal : ∀ y, da y = j y - C * a y - k * a y * (a y - d y))
    (hzt : Tracks x z L (fun y => L * P y)) (hdt : Tracks x d (1 + L) (fun y => L * P y))
    (hqx : ∀ y, |dx y| ≤ P y) (hqz : ∀ y, |dz y| ≤ P y)
    (hqd : ∀ y, |dd y| ≤ P y) (hqa : ∀ y, |da y / (k * a y)| ≤ P y) :
    ∃ W : ℝ, ∀ (γ : C(ℝ, Y)) (l h : ℝ), l ≤ h →
    (∀ t ∈ Ioo l h, HasDerivAt (fun s => x (γ s)) (dx (γ t)) t) →
    (∀ t ∈ Ioo l h, HasDerivAt (fun s => z (γ s)) (dz (γ t)) t) →
    (∀ t ∈ Ioo l h, HasDerivAt (fun s => d (γ s)) (dd (γ t)) t) →
    let ν := occupation γ l h
    (∫ y, (B * z y - m * x y) * dd y +
      (B * dz y + K * dx y) * (A / k * Real.log (a y)) + A * da y ^ 2 / (k * a y) ∂ν) ≤
    loss B K L J m E N (A / k) * (∫ y, P y ^ 2 ∂ν) +
      (∫ y, A * da y ^ 2 / (k * a y) ∂ν) + W := by
  have hP (y : Y) := (abs_nonneg _).trans (hqx y)
  have cr : Continuous (fun y => A * da y ^ 2 / (k * a y)) := by
    fun_prop (disch := exact fun y => mul_ne_zero hk.ne' (hpos y).ne')
  have cp (M : ℝ) (hM : 0 < M) : Continuous (fun y => capped A k M (a y)) := by
    unfold capped
    fun_prop (disch := exact fun y => (lt_min (hpos y) (div_pos hM ha)).ne')
  have ht (M : ℝ) (hM : 0 < M) := cap_majorant x z d a j da P A k M B K C L J
    ha hk hM hb.le hK hl hJ hzt hdt hpos hj hsrc hbal hqa
  obtain ⟨W,H⟩ := pairing_window x d (fun y => B * z y - m * x y) dx dd P
    (1 + L) (B * L + m) (by positivity) (by positivity) cx cd (by fun_prop) cdx cdd cP
    (hdt.weaken (fun y => by linarith [hP y])) (hzt.affine hb.le hm hP) hqx hqd
  obtain ⟨W₁,H₁⟩ := pairing_window x z _ dx dz P L _ hl
    (show 0 ≤ capSlope B K L J N (A / k) by unfold capSlope; positivity)
    cx cz (cp N hN) cdx cdz cP hzt (ht N hN) hqx hqz
  have hid : Tracks x x 1 (fun _ => 0) := ⟨id, by simp, by simp⟩
  obtain ⟨W₂,H₂⟩ := pairing_window x x _ dx dx P 1 _ (by norm_num)
    (show 0 ≤ capSlope B K L J (B * E) (A / k) by unfold capSlope; positivity)
    cx cx (cp _ (mul_pos hb hE)) cdx cdx cP
    (hid.weaken (fun y => by simpa using hP y)) (ht _ (mul_pos hb hE)) hqx hqx
  refine ⟨W + B * W₁ + K * W₂, ?_⟩
  intro γ l h hlh hx' hz' hd' ν
  have hd := H γ l h hlh hx' hd'
  have h₁ := H₁ γ l h hlh hx' hz'
  have h₂ := H₂ γ l h hlh hx' hx'
  apply (split_caps ν x z a dx dz dd _ A k B K m E N ha hk hb hK hm hE hN
    cx cz ca cdx cdz cdd cr hx hz hpos hn he).trans
  unfold loss
  linarith only [hd, mul_le_mul_of_nonneg_left h₁ hb.le, mul_le_mul_of_nonneg_left h₂ hK]

/-- Charge the storage decrement at the same weight as dissipation. -/
theorem pay_window {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    (a j da D F : Y → ℝ) (A k J α l C W₀ : ℝ)
    (ha : 0 < A) (hk : 0 < k) (hJ : 0 < J) (hα : 0 ≤ α) (hl : 0 ≤ l)
    (hp : ∀ z, 0 < a z) (hj : ∀ z, J ≤ j z) (hu : ∀ z, a z ≤ α)
    (ca : Continuous a) (cj : Continuous j) (cda : Continuous da) (cD : Continuous D)
    (cf : Continuous F)
    (he : (∫ z, dissipationCost A k (a z) (j z) (da z) ∂ν) ≤ (∫ z, F z ∂ν) + W₀)
    (hf : ∀ z, F z ≤ C * D z ^ 2) :
    l * (∫ z, (D z + |da z / (k * a z)|) ^ 2 ∂ν) + (∫ z, A * da z ^ 2 / (k * a z) ∂ν) ≤
      (2 * l + weight l J α A⁻¹ (A / k) * C) * (∫ z, D z ^ 2 ∂ν) +
        weight l J α A⁻¹ (A / k) * W₀ := by
  have hn : ∀ z, a z ≠ 0 := fun z => (hp z).ne'
  have hn' : ∀ z, k * a z ≠ 0 := fun z => mul_ne_zero hk.ne' (hn z)
  let W := weight l J α A⁻¹ (A / k)
  have hw : 0 ≤ W := by unfold W weight; positivity
  let T := fun z => dissipationCost A k (a z) (j z) (da z)
  have ct : Continuous T := by unfold T dissipationCost; fun_prop
  have hi (f : Y → ℝ) (h : Continuous f) : Integrable f ν :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₁ : (∫ z, T z ∂ν) ≤ C * (∫ z, D z ^ 2 ∂ν) + W₀ := by
    rw [← integral_const_mul]
    exact he.trans (add_le_add (integral_mono (hi F cf) (hi _ (by fun_prop)) hf) le_rfl)
  have h₂ := integral_mono (μ := ν) (hi _ (by fun_prop)) (hi _ (by fun_prop))
    (show (fun z => l * (D z + |da z / (k * a z)|) ^ 2 + A * da z ^ 2 / (k * a z)) ≤
      fun z => 2 * l * D z ^ 2 + W * T z from
      fun z => pay A k _ _ _ J α l _ ha hk (hp z) hJ (hj z) (hu z) hl)
  simp (disch := apply hi; fun_prop) only [integral_add, integral_const_mul] at h₂
  apply h₂.trans
  unfold W weight at *
  linarith only [mul_le_mul_of_nonneg_left h₁ hw]

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- Uniform upper bound for increments of a continuous observable. -/
theorem increment_cost (f : Y → ℝ) (hf : Continuous f) :
    ∃ B : ℝ, ∀ a b, f a - f b ≤ B := by
  have hc : Continuous (fun z : Y × Y => f z.1 - f z.2) := by fun_prop
  obtain ⟨B,hB⟩ := (isCompact_univ.image hc).bddAbove
  exact ⟨B, fun a b => hB ⟨(a,b), mem_univ _, rfl⟩⟩

/-- The physical upper estimate with a fixed cost independent of duration. -/
theorem upper_window [Nonempty Y]
    (k : Fin 11 → ℝ) (m E R N J L α ρ : ℝ) (y : C(Y, Fin 8 → ℝ))
    (ha : 0 < k 0) (hb : 0 < k 1) (ht : 0 ≤ k 7) (hk : 0 < k 8)
    (hK : 0 ≤ k 9 + k 10) (ho : 0 ≤ k 10) (hm : 0 ≤ m)
    (hE : 0 < E) (hN : 0 < N) (hJ : 0 < J) (hl : 0 ≤ L) (hα : 0 ≤ α)
    (hy : ∀ z, envzCons (y z) = ![E, R])
    (hx : ∀ z, 0 ≤ poolX (y z)) (hz : ∀ z, y z 1 ≤ E)
    (hpos : ∀ z, 0 < y z 0) (hu : ∀ z, y z 0 ≤ α) (hn : ∀ z, k 0 * y z 0 ≤ N)
    (hj : ∀ z, J ≤ k 1 * y z 1 + (k 9 + k 10) * poolX (y z))
    (hL : ∀ z, 0 ≤ k 0 + m + (k 9 + k 10) + k 8 * y z 6)
    (hzt : Tracks (fun z => poolX (y z)) (fun z => y z 1) L
      (fun z => L * speed k m E R (y z)))
    (hdt : Tracks (fun z => poolX (y z)) (fun z => deficit (y z)) (1 + L)
      (fun z => L * speed k m E R (y z))) :
    let v := fun z => velocity k m E R (y z)
    ∃ W : ℝ, ∀ (γ : C(ℝ, Y)) (s t : ℝ), s ≤ t →
    (∀ r ∈ Ioo s t, ∀ i, HasDerivAt (fun w => y (γ w) i) (v (γ r) i) r) →
    let ν := occupation γ s t
    let S := fun i => ∫ z, group (k 10 / k 0 - ρ) (v z) i ^ 2 ∂ν
    (∫ z, (v z 0 + v z 7) * (v z 0 - v z 6) ∂ν) ≤
      factor (k 1) m (k 7) (k 10) (k 9 + k 10) E N J L α (k 0)⁻¹ (k 0 / k 8) ρ *
        (S 0 + S 1 + S 2 + S 3 + S 4) + W := by
  intro v
  let X := fun z => poolX (y z)
  let a := fun z => y z 0
  let da := fun z => v z 0
  let x := fun z => v z 0 + v z 7
  let u := fun z => v z 6 + v z 7
  let K := k 9 + k 10
  let j := fun z => k 1 * y z 1 + K * X z
  let θ := k 10 / k 0 - ρ
  let D := fun z => base (k 10 / k 0) θ (v z)
  let P := fun z => D z + |da z / (k 8 * a z)|
  have hv (i : Fin 8) : Continuous (fun z => v z i) := by
    fin_cases i <;> simp only [v, velocity, envz_field, Fin.isValue] <;> fun_prop
  have cx : Continuous X := by unfold X poolX; fun_prop
  have ca : Continuous a := by unfold a; fun_prop
  have cda : Continuous da := hv 0
  have cj : Continuous j := by unfold j; fun_prop
  have cD : Continuous D := by
    simp only [D, base, totalSquare, group, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue]
    fun_prop
  have cP : Continuous P := by
    unfold P
    fun_prop (disch := exact fun z => mul_ne_zero hk.ne' (hpos z).ne')
  have h (z : Y) := base_bounds (k 10 / k 0) θ (v z) (velocity_totals k m E R _ (hy z))
  have hD (z : Y) : 0 ≤ D z := (abs_nonneg _).trans (h z).1
  have hP (z : Y) : D z ≤ P z := le_add_of_nonneg_right (abs_nonneg _)
  have hs (z : Y) : L * speed k m E R (y z) ≤ L * P z :=
    mul_le_mul_of_nonneg_left ((h z).2.2.2.2.2.trans (hP z)) hl
  have hdd (z : Y) : |v z 0 - v z 6| ≤ D z := by
    rw [show v z 0 - v z 6 = x z - u z by unfold x u; ring]
    exact (h z).2.2.2.2.1
  have he (z : Y) : x z = k 1 * y z 1 - m * X z - k 0 * a z := by
    simp [x, a, X, poolX, v, velocity, envz_field]
    ring
  have hbal (z : Y) : da z = j z - (k 0 + m + K) * a z -
      k 8 * a z * (a z - deficit (y z)) := by
    simp [da, a, j, X, poolX, K, deficit, v, velocity, envz_field]
    ring
  obtain ⟨W,H⟩ := nonlinear_window X (fun z => y z 1) (fun z => deficit (y z)) a j x
    (fun z => v z 1) (fun z => v z 0 - v z 6) da P (k 0) (k 8) (k 1) K
    (k 0 + m + K) m E N J L ha hk hb hK hm hE hN hJ hl cx (by fun_prop)
    (by unfold deficit; fun_prop) ca ((hv 0).add (hv 7)) (hv 1) ((hv 0).sub (hv 6))
    cda cP hx hz hpos hn he hj (fun _ => rfl) hbal
    (hzt.weaken hs) (hdt.weaken hs)
    (fun z => (h z).1.trans (hP z)) (fun z => (h z).2.2.1.trans (hP z))
    (fun z => (hdd z).trans (hP z)) (fun z => le_add_of_nonneg_left (hD z))
  let l := loss (k 1) K L J m E N (k 0 / k 8)
  have hl' : 0 ≤ l := by unfold l loss capSlope K; positivity
  let F := fun z => forcing (k 0) (k 8) (k 10) (j z) (k 1 * v z 1 + K * x z) (x z) (u z)
    (k 1 * v z 1 - m * x z) (k 7 * v z 5 - k 10 * x z - m * u z)
  have cF : Continuous F := by
    unfold F forcing x u
    fun_prop (disch := exact fun z => mul_ne_zero hk.ne' (hJ.trans_le (hj z)).ne')
  let U := fun z => storage (k 0) (k 8) (a z) (da z) (x z) (u z)
  let T := fun z => primitive (k 0) (k 8) (k 0 + m + K) (a z) (deficit (y z)) (j z)
  have cn : ∀ z, a z ≠ 0 := fun z => (hpos z).ne'
  obtain ⟨W₁,H₁⟩ := increment_cost U (by unfold U storage x u; fun_prop)
  obtain ⟨W₂,H₂⟩ := increment_cost T (by unfold T primitive deficit; fun_prop)
  refine ⟨W + weight l J α (k 0)⁻¹ (k 0 / k 8) * W₁ + W₂, ?_⟩
  intro γ s t hst hdy ν S
  have hrem := removal_identity_window γ s t hst k m E R y hk.ne' cn hdy
  have ht' := H γ s t hst (fun r hr => (hdy r hr 0).add (hdy r hr 7))
    (fun r hr => hdy r hr 1) (fun r hr => (hdy r hr 0).sub (hdy r hr 6))
  have hw := weighted_flow_window γ s t hst k m E R y ha hk hpos hdy
    (fun z => hJ.trans_le (hj z)) hL
  have hw' : (∫ z, dissipationCost (k 0) (k 8) (a z) (j z) (da z) ∂ν) ≤
      (∫ z, F z ∂ν) + W₁ := by
    have h₁ := H₁ (γ s) (γ t)
    unfold U at h₁
    linarith! only [hw,h₁]
  have hi := pay_window ν a j da D F (k 0) (k 8) J α l
    (costFactor (k 1) m (k 7) (k 10) K J (k 0)⁻¹ (k 0 / k 8)) W₁ ha hk hJ hα hl'
    hpos hj hu ca cj cda cD cF hw' (fun z =>
      forcing_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hk ho hb.le hm ht hK hJ (hj z)
        (h z).1 (h z).2.1 (h z).2.2.1 (h z).2.2.2.1 (h z).2.2.2.2.1)
  unfold D at hi
  rw [base_integral ν _ _ v hv] at hi
  have h₂ := H₂ (γ s) (γ t)
  unfold T deficit at h₂
  unfold factor
  rw [← div_eq_mul_inv]
  linarith! only [hrem,ht',hi,h₂]


open scoped Topology
universe v

/-- Uniform finite energy of all five signals on any path in the neighborhood
with the release cap and a positive lower bound on the source. -/
theorem window_energy (p : Rates) (r E₀ K₀ J : ℝ)
    (hc : 0 < p 0) (hd : 0 < p 1) (hf : 0 < p 2) (hg : 0 < p 3)
    (hv : 0 < p 4) (hu : 0 < p 5) (hj : 0 < p 6) (ho : 0 ≤ p 7) (hr : 0 ≤ r)
    (hρ : p 8 = p 7 * r) (hb : p 9 = 0) (hm : p 10 = 0) (hJ : 0 < J) :
    ∃ U ∈ 𝓝 ((p, r, 0, E₀, K₀, 0) : Regime),
    ∀ {Z : Type v} [MetricSpace Z] [CompactSpace Z] [Nonempty Z]
      (k : Fin 11 → ℝ) (m E R : ℝ) (y : C(Z, Fin 8 → ℝ)),
      (∀ i, 0 < k i) → 0 ≤ m → 0 < E → (∀ z, envzCons (y z) = ![E, R]) →
      (∀ z i, 0 ≤ y z i) → (∀ z, 0 < y z 0) →
      (∀ z, J ≤ k 1 * y z 1 + (k 9 + k 10) * poolX (y z)) →
      (∀ z, regime k m E (y z) ∈ U) →
      (∀ z, k 0 * y z 0 ≤ (k 1 + (k 9 + k 10)) * E) →
      ∃ B : ℝ, ∀ (γ : C(ℝ, Z)) (s t : ℝ), s ≤ t →
      (∀ u ∈ Ioo s t, ∀ i, HasDerivAt (fun w => y (γ w) i)
        (velocity k m E R (y (γ u)) i) u) →
      ∀ i : Fin 5, (∫ u in s..t,
        group (k 10 / k 0 - p 8) (velocity k m E R (y (γ u))) i ^ 2) ≤ B := by
  have had : admissible p :=
    ⟨hc, hd.le, hf, hg.le, hv, hu.le, hj, hρ.symm ▸ mul_nonneg ho hr, hb.ge, hm.ge⟩
  obtain ⟨L, hl, htrack⟩ := pool_tracking.{v} (isCompact_singleton (x := p))
    (Set.singleton_nonempty _) (by simpa using had)
  obtain ⟨U₁, hu₁, h₁⟩ := htrack p rfl
  obtain ⟨U₂, hu₂, C, hc₀, h₂⟩ := occupation_estimate.{v} p r hc hd hf hg hv hu hj ho hr hρ hb hm
  let s₀ : Regime := (p, r, 0, E₀, K₀, 0)
  have hn : ∀ᶠ s in 𝓝 s₀, s.1 ∈ U₁ ∧ s.1 ∈ U₂ :=
    continuous_fst.continuousAt.preimage_mem_nhds
      (Filter.inter_mem hu₁ hu₂)
  have hsmall := small_comparison p r E₀ K₀ J L C⁻¹ hb hm hJ
  refine ⟨_, hn.and hsmall, ?_⟩
  intro Z _ _ _ k m E R y hk hmg hE hy hnn ha hsrc hU hcap
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  obtain ⟨W,H⟩ := h₂ k m E R y (hk 0).ne' hy (fun z => (hU z).1.2)
  obtain ⟨htz, htd⟩ := h₁ k m E R y (hk 0).ne' hy (fun z => (hU z).1.1)
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (show Continuous (fun z => y z 0) by fun_prop).continuousOn
  have hmax (w : Z) : y w 0 ≤ y z 0 := hz (Set.mem_univ w)
  have hy₁ (w : Z) : y w 1 ≤ E := by
    have he : y w 0 + y w 1 + y w 2 + y w 3 + y w 5 + y w 7 = E := congrFun (hy w) 0
    linarith [hnn w 0, hnn w 2, hnn w 3, hnn w 5, hnn w 7]
  have hK := add_pos (hk 9) (hk 10)
  obtain ⟨V,G⟩ := upper_window k m E R ((k 1 + (k 9 + k 10)) * E) J L (y z 0)
    (p 8) y (hk 0) (hk 1) (hk 7).le (hk 8) hK.le (hk 10).le hmg hE
    (mul_pos (add_pos (hk 1) hK) hE) hJ hl.le (hnn z 0) hy
    (fun w => add_nonneg (hnn w 0) (hnn w 7)) hy₁ ha hmax
    hcap
    hsrc (fun w => add_nonneg (add_nonneg (add_nonneg (hk 0).le hmg) hK.le)
      (mul_nonneg (hk 8).le (hnn w 6))) htz htd
  let v := fun w => velocity k m E R (y w)
  let c := comparison J L (p 8) (regime k m E (y z))
  have hlt : |c| * C⁻¹ < 1 / 8 := (hU z).2
  rw [← div_eq_mul_inv, div_lt_iff₀ hc₀] at hlt
  have hgap : 0 < C - c := by linarith [le_abs_self c]
  refine ⟨(V + W) / (C - c), ?_⟩
  intro γ s t hst hdy i
  let ν := occupation γ s t
  have hlo := H γ s t hst hdy
  have hup := G γ s t hst hdy
  let I := ∫ w, (v w 0 + v w 7) ^ 2 ∂ν
  let S := fun i => ∫ w, group (k 10 / k 0 - p 8) (v w) i ^ 2 ∂ν
  let T := S 0 + S 1 + S 2 + S 3 + S 4
  have hs (i : Fin 5) : 0 ≤ S i := integral_nonneg (fun _ => sq_nonneg _)
  have hi : 0 ≤ I := integral_nonneg (fun _ => sq_nonneg _)
  have ht : S i ≤ T := by
    unfold T
    fin_cases i <;> simp only [Fin.isValue] <;> linarith! [hs 0, hs 1, hs 2, hs 3, hs 4]
  have hv (i : Fin 8) : Continuous (fun w => v w i) := by
    fin_cases i <;> simp only [v, velocity, envz_field, Fin.isValue] <;> fun_prop
  rw [← occupation_integral γ s t hst (fun w => group (k 10 / k 0 - p 8) (v w) i ^ 2)
    (by fin_cases i <;> simp only [group, Fin.isValue, Fin.reduceFinMk] <;> fun_prop)]
  apply ht.trans
  rw [le_div_iff₀ hgap]
  unfold T S c I at *
  linarith! only [hlo,hup,hi]

end LeanTheory.CRN.Design.Phase
