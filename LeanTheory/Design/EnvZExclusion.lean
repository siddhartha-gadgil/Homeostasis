/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZBudget

/-! # Exclusion of nonstationary compact flows near the rare-capture limit -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Phase
open MeasureTheory
open scoped Topology

/-- Factor converting the five squared velocities into an upper bound on
the physical pairing. The last arguments are 1/A, A/k and frozen O/A. -/
def factor (B m T O K E N J L α r q ρ : ℝ) : ℝ :=
  let l := loss B K L J m E N q
  (2 * l + weight l J α r q * costFactor B m T O K J r q) * scale (O * r) (O * r - ρ) ^ 2

/-- The upper factor vanishes at zero capture, dilution, release-to-association
ratio and free ADP-bound EnvZ bound. -/
theorem factor_zero (T O K E N J L r ρ : ℝ) : factor 0 0 T O K E N J L 0 r 0 ρ = 0 := by
  simp [factor, weight, loss, capSlope]

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (ν : Measure Y) [IsFiniteMeasure ν]

/-- Express the integrated squared base speed in the five spectral energies. -/
theorem base_integral (ρ θ : ℝ) (v : Y → Fin 8 → ℝ) (hv : ∀ i, Continuous (fun z => v z i)) :
    let S := fun i => ∫ z, group θ (v z) i ^ 2 ∂ν
    (∫ z, base ρ θ (v z) ^ 2 ∂ν) = scale ρ θ ^ 2 * (S 0 + S 1 + S 2 + S 3 + S 4) := by
  intro S
  have hi (f : Y → ℝ) (h : Continuous f) : Integrable f ν :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h (z : Y) : base ρ θ (v z) ^ 2 = scale ρ θ ^ 2 * totalSquare (group θ (v z)) := by
    rw [base, mul_pow, Real.sq_sqrt (by unfold totalSquare; positivity)]
  simp only [h, integral_const_mul, totalSquare, S]
  have hc (i : Fin 5) : Continuous (fun z => group θ (v z) i) := by
    fin_cases i <;> simp only [group, Fin.isValue] <;> fun_prop
  simp (disch := apply hi; fun_prop) only [integral_add]

/-- Upper bound on the physical pairing for the balanced field. The two
tracking hypotheses are supplied by pool_tracking on a coefficient neighborhood. -/
theorem upper_flow [Nonempty Y] (φ : C(ℝ × Y, Y)) (h₀ : ∀ z, φ (0, z) = z)
    (hp : ∀ t, MeasurePreserving (fun z => φ (t, z)) ν ν)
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
    (∀ z t i, HasDerivAt (fun s => y (φ (s, z)) i) (v (φ (t, z)) i) t) →
    let S := fun i => ∫ z, group (k 10 / k 0 - ρ) (v z) i ^ 2 ∂ν
    (∫ z, (v z 0 + v z 7) * (v z 0 - v z 6) ∂ν) ≤
      factor (k 1) m (k 7) (k 10) (k 9 + k 10) E N J L α (k 0)⁻¹ (k 0 / k 8) ρ *
        (S 0 + S 1 + S 2 + S 3 + S 4) := by
  intro v hdy S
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
  have hrem := removal_identity ν φ h₀ hp k m E R y hk.ne' (fun z => (hpos z).ne') hdy
  apply hrem.le.trans
  have ht' := nonlinear ν φ h₀ hp X (fun z => y z 1) (fun z => deficit (y z)) a j x
    (fun z => v z 1) (fun z => v z 0 - v z 6) da P (k 0) (k 8) (k 1) K
    (k 0 + m + K) m E N J L ha hk hb hK hm hE hN hJ hl cx (by fun_prop)
    (by unfold deficit; fun_prop) ca ((hv 0).add (hv 7)) (hv 1) ((hv 0).sub (hv 6))
    cda cP hx hz hpos hn he hj (fun _ => rfl) hbal
    (fun z t => (hdy z t 0).add (hdy z t 7)) (fun z t => hdy z t 1)
    (fun z t => (hdy z t 0).sub (hdy z t 6)) (hzt.weaken hs) (hdt.weaken hs)
    (fun z => (h z).1.trans (hP z)) (fun z => (h z).2.2.1.trans (hP z))
    (fun z => (hdd z).trans (hP z)) (fun z => le_add_of_nonneg_left (hD z))
  apply ht'.trans
  let l := loss (k 1) K L J m E N (k 0 / k 8)
  have hl' : 0 ≤ l := by unfold l loss capSlope K; positivity
  let F := fun z => forcing (k 0) (k 8) (k 10) (j z) (k 1 * v z 1 + K * x z) (x z) (u z)
    (k 1 * v z 1 - m * x z) (k 7 * v z 5 - k 10 * x z - m * u z)
  have cF : Continuous F := by
    unfold F forcing x u
    fun_prop (disch := exact fun z => mul_ne_zero hk.ne' (hJ.trans_le (hj z)).ne')
  have hw := weighted_flow ν φ h₀ hp k m E R y ha hk hpos hdy (fun z => hJ.trans_le (hj z)) hL
  have hi := integrated_pay ν a j da D F (k 0) (k 8) J α l
    (costFactor (k 1) m (k 7) (k 10) K J (k 0)⁻¹ (k 0 / k 8)) ha hk hJ hα hl'
    hpos hj hu ca cj cda cD cF hw (fun z =>
      forcing_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hk ho hb.le hm ht hK hJ (hj z)
        (h z).1 (h z).2.1 (h z).2.2.1 (h z).2.2.2.1 (h z).2.2.2.2.1)
  apply hi.trans
  unfold D factor
  rw [base_integral ν _ _ v hv, ← div_eq_mul_inv, mul_assoc]


/-- Local data of a state. After the eleven effective rates come 1/A, A/k,
the sensor total, the removal exit rate and the free ADP-bound sensor. -/
abbrev Regime := Rates × ℝ × ℝ × ℝ × ℝ × ℝ

/-- Map the eight-species state and rates to the data controlling the comparison. -/
def regime (k : Fin 11 → ℝ) (m E : ℝ) (y : Fin 8 → ℝ) : Regime :=
  (coefficients k m y, (k 0)⁻¹, k 0 / k 8, E, k 9 + k 10, y 0)

/-- Evaluate the factor at a state maximizing free ADP-bound EnvZ.
The cap parameter is (B+K)E. -/
def comparison (J L ρ : ℝ) (s : Regime) : ℝ :=
  let (p, r, q, E, K, α) := s
  factor (p 9) (p 10) (p 6) (p 7) K E ((p 9 + K) * E) J L α r q ρ

/-- The upper coefficient is arbitrarily small near the corner. -/
theorem small_comparison (p : Rates) (r E K J L C : ℝ)
    (hb : p 9 = 0) (hm : p 10 = 0) (_hJ : 0 < J) :
    ∀ᶠ s in 𝓝 ((p, r, 0, E, K, 0) : Regime), |comparison J L (p 8) s| * C < 1 / 8 := by
  have hc : Continuous (fun s => |comparison J L (p 8) s| * C) := by
    unfold comparison factor loss capSlope weight costFactor scale
    fun_prop (disch := exact fun _ => _hJ.ne')
  apply (isOpen_lt hc continuous_const).mem_nhds
  change |comparison J L (p 8) (p, r, 0, E, K, 0)| * C < 1 / 8
  simp only [comparison, hb, hm, factor_zero, abs_zero, zero_mul]
  norm_num

/-- At the maximum of a, the supply from the two other sensor states
bounds the release flux uniformly even for fast release. -/
theorem release_bound {Z : Type*} [TopologicalSpace Z]
    (φ : C(ℝ × Z, Z)) (h₀ : ∀ z, φ (0, z) = z) (k : Fin 11 → ℝ) (m E R : ℝ)
    (y : C(Z, Fin 8 → ℝ)) (z : Z) (hmax : ∀ w, y w 0 ≤ y z 0)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hy : envzCons (y z) = ![E, R]) (hn : ∀ i, 0 ≤ y z i)
    (hdy : HasDerivAt (fun s => y (φ (s, z)) 0) (velocity k m E R (y (φ (0, z))) 0) 0) :
    k 0 * y z 0 ≤ (k 1 + (k 9 + k 10)) * E := by
  have hl : IsLocalMax (fun s => y (φ (s, z)) 0) 0 :=
    Filter.Eventually.of_forall (fun t => by dsimp only; rw [h₀]; exact hmax _)
  have hh := hl.hasDerivAt_eq_zero hdy
  simp only [h₀, velocity, envz_field, Matrix.cons_val_zero, zero_sub] at hh
  have he : y z 0 + y z 1 + y z 2 + y z 3 + y z 5 + y z 7 = E := congrFun hy 0
  have hz : y z 1 ≤ E := by linarith [hn 0, hn 2, hn 3, hn 5, hn 7]
  have hr : y z 7 ≤ E := by linarith [hn 0, hn 1, hn 2, hn 3, hn 5]
  linarith only [hh, mul_le_mul_of_nonneg_left hz (hk 1).le,
    mul_le_mul_of_nonneg_left hr (add_pos (hk 9) (hk 10)).le,
    mul_nonneg (mul_nonneg (hk 8).le (hn 0)) (hn 6), mul_nonneg hm (hn 0)]


universe v

/-- Near the rare-capture corner every nonempty compact flow of the balanced
eight-species system contains a steady state, provided the removal source
is bounded below and the free ADP-bound sensor is positive. No invariant
measure or residual estimate is assumed. -/
theorem compact_exclusion (p : Rates) (r E₀ K₀ J : ℝ)
    (hc : 0 < p 0) (hd : 0 < p 1) (hf : 0 < p 2) (hg : 0 < p 3)
    (hv : 0 < p 4) (hu : 0 < p 5) (hj : 0 < p 6) (ho : 0 ≤ p 7) (hr : 0 ≤ r)
    (hρ : p 8 = p 7 * r) (hb : p 9 = 0) (hm : p 10 = 0) (hJ : 0 < J) :
    ∃ U ∈ 𝓝 ((p, r, 0, E₀, K₀, 0) : Regime),
    ∀ {Z : Type v} [MetricSpace Z] [CompactSpace Z] [Nonempty Z]
      (φ : C(ℝ × Z, Z)), (∀ z, φ (0, z) = z) → (∀ t s z, φ (t + s, z) = φ (t, φ (s, z))) →
    ∀ (k : Fin 11 → ℝ) (m E R : ℝ) (y : C(Z, Fin 8 → ℝ)),
      (∀ i, 0 < k i) → 0 ≤ m → 0 < E → (∀ z, envzCons (y z) = ![E, R]) →
      (∀ z i, 0 ≤ y z i) → (∀ z, 0 < y z 0) →
      (∀ z, J ≤ k 1 * y z 1 + (k 9 + k 10) * poolX (y z)) →
      (∀ z, regime k m E (y z) ∈ U) →
      (∀ z t i, HasDerivAt (fun s => y (φ (s, z)) i) (velocity k m E R (y (φ (t, z))) i) t) →
      ∃ z, Growth.Steady k m E R (y z) := by
  have had : admissible p :=
    ⟨hc, hd.le, hf, hg.le, hv, hu.le, hj, hρ.symm ▸ mul_nonneg ho hr, hb.ge, hm.ge⟩
  obtain ⟨L, hl, htrack⟩ := pool_tracking.{v} (isCompact_singleton (x := p))
    (Set.singleton_nonempty _) (by simpa using had)
  obtain ⟨U₁, hu₁, h₁⟩ := htrack p rfl
  obtain ⟨U₂, hu₂, C, _, h₂⟩ := flow_estimate.{v} p r hc hd hf hg hv hu hj ho hr hρ hb hm
  obtain ⟨U₃, hu₃, h₃⟩ := strict_flow.{v} p r hc hd hf hg hv hu hj ho hr hρ hb hm
  let s₀ : Regime := (p, r, 0, E₀, K₀, 0)
  have hn : ∀ᶠ s in 𝓝 s₀, s.1 ∈ U₁ ∧ s.1 ∈ U₂ ∧ s.1 ∈ U₃ :=
    continuous_fst.continuousAt.preimage_mem_nhds
      (Filter.inter_mem hu₁ (Filter.inter_mem hu₂ hu₃))
  have hsmall := small_comparison p r E₀ K₀ J L C hb hm hJ
  refine ⟨_, hn.and hsmall, ?_⟩
  intro Z _ _ _ φ h₀ hadd k m E R y hk hmg hE hy hnn ha hsrc hU hdy
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  by_contra! hne
  obtain ⟨ν, hν, hp, hpos, hlow⟩ := h₃ φ h₀ hadd k m E R y (hk 0).ne' hy
    (fun z => (hU z).1.2.2) hne hdy
  have hsum := (h₂ ν φ h₀ hp k m E R y (hk 0).ne' hy (fun z => (hU z).1.2.1) hdy).2
  obtain ⟨htz, htd⟩ := h₁ k m E R y (hk 0).ne' hy (fun z => (hU z).1.1)
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (show Continuous (fun z => y z 0) by fun_prop).continuousOn
  have hmax (w : Z) : y w 0 ≤ y z 0 := hz (Set.mem_univ w)
  have hnz := release_bound φ h₀ k m E R y z hmax hk hmg (hy z) (hnn z) (hdy z 0 0)
  have hy₁ (w : Z) : y w 1 ≤ E := by
    have he : y w 0 + y w 1 + y w 2 + y w 3 + y w 5 + y w 7 = E := congrFun (hy w) 0
    linarith [hnn w 0, hnn w 2, hnn w 3, hnn w 5, hnn w 7]
  have hK := add_pos (hk 9) (hk 10)
  have hup := upper_flow ν φ h₀ hp k m E R ((k 1 + (k 9 + k 10)) * E) J L (y z 0)
    (p 8) y (hk 0) (hk 1) (hk 7).le (hk 8) hK.le (hk 10).le hmg hE
    (mul_pos (add_pos (hk 1) hK) hE) hJ hl.le (hnn z 0) hy
    (fun w => add_nonneg (hnn w 0) (hnn w 7)) hy₁ ha hmax
    (fun w => (mul_le_mul_of_nonneg_left (hmax w) (hk 0).le).trans hnz)
    hsrc (fun w => add_nonneg (add_nonneg (add_nonneg (hk 0).le hmg) hK.le)
      (mul_nonneg (hk 8).le (hnn w 6))) htz htd hdy
  let v := fun w => velocity k m E R (y w)
  let I := ∫ w, (v w 0 + v w 7) ^ 2 ∂ν
  let S := fun i => ∫ w, group (k 10 / k 0 - p 8) (v w) i ^ 2 ∂ν
  let T := S 0 + S 1 + S 2 + S 3 + S 4
  let c := comparison J L (p 8) (regime k m E (y z))
  have hs (i : Fin 5) : 0 ≤ S i := integral_nonneg (fun _ => sq_nonneg _)
  have ht : 0 ≤ T := add_nonneg (add_nonneg (add_nonneg (add_nonneg (hs 0) (hs 1))
    (hs 2)) (hs 3)) (hs 4)
  have hle : I / 8 ≤ c * T := hlow.trans hup
  have hlt : |c| * C < 1 / 8 := (hU z).2
  have hupp : I / 8 ≤ |c| * (C * I) :=
    (hle.trans (mul_le_mul_of_nonneg_right (le_abs_self c) ht)).trans
      (mul_le_mul_of_nonneg_left hsum (abs_nonneg c))
  have hi : 0 < I := hpos
  linarith only [hupp, mul_lt_mul_of_pos_right hlt hi]

end LeanTheory.CRN.Design.Phase
