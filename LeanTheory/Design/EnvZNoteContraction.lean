/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZGrowth
public import Mathlib.Analysis.ODE.Gronwall

/-!
# EnvZ–OmpR under growth dilution: a contraction condition for global convergence

The growth system is `ẋ = F_k(x) + m((0,E,0,0,I,0,0,0) − x)` (`growthField`); a solution on
`[0, ∞)` is a hypothesis (`GrowthTrajectory`, one-sided derivatives within `[0, ∞)`, as for
`MassActionTrajectory`).

Main result (`contraction`): if `x⋆` is a positive equilibrium and
`m² > (k₆p⋆ + k₉a⋆)(k₆r⋆ + k₉y⋆)` (paper indexing; Lean `k 5`, `k 8`), every nonnegative
trajectory converges to `x⋆`.

Proof. The pool deviations `E_x − E`, `I_x − I` solve `ė = −m e` (`pool_eq_exp`) and decay. The
sensor list `(a,z,t,p,c,h)` and the regulator list `(r,c,y,h)` are linear Markov systems driven by
`(r, y)` and `(p, a)`. For the list norms `N_E = Σ|δxᵢ|`, `N_I = Σ|δxᵢ|` the right derivatives
(`hasDerivWithinAt_abs_right`, with the sign `sgnD`) satisfy (`sensor_ineq`, `regulator_ineq`)
`D⁺N_E ≤ −m N_E + 2k₆p⋆|δr| + 2k₉a⋆|δy|`, `D⁺N_I ≤ −m N_I + 2k₆r⋆|δp| + 2k₉y⋆|δa|`, and
`2|δr| ≤ N_I + |I_x − I|` etc. (`two_abs_le4`, `two_abs_le6`). A weighted sum
`w_E N_E + w_I N_I` (`metzler_weights`) then satisfies `D⁺N ≤ −c N + g(t)` with `g → 0`, and the
comparison lemma `tendsto_zero_of_right_deriv_le` (Grönwall) gives `N → 0`.
-/

@[expose] public section
noncomputable section

namespace LeanTheory.CRN.Design.Growth

open Filter Topology Set

/-! ### The growth system and its trajectories -/

/-- The growth field `F_k(x) + m((0,E,0,0,I,0,0,0) − x)`. -/
def growthField (k : Fin 11 → ℝ) (m E I : ℝ) (x : Fin 8 → ℝ) : Fin 8 → ℝ :=
  fun i => envzNet.massActionField k x i + m * (![0,E,0,0,I,0,0,0] i - x i)

theorem steady_iff_growthField {k : Fin 11 → ℝ} {m E I : ℝ} {x : Fin 8 → ℝ} :
    Steady k m E I x ↔ growthField k m E I x = 0 :=
  ⟨fun h => funext h, fun h i => congrFun h i⟩

theorem growthField_eq (k : Fin 11 → ℝ) (m E I : ℝ) (x : Fin 8 → ℝ) :
    growthField k m E I x =
      ![-k 0 * x 0 + k 9 * x 7 + k 10 * x 7 + k 1 * x 1 - k 8 * x 0 * x 6 - m * x 0,
        k 0 * x 0 - k 1 * x 1 - k 2 * x 1 + k 3 * x 2 + k 7 * x 5 + m * (E - x 1),
        k 2 * x 1 - k 3 * x 2 - k 4 * x 2 - m * x 2,
        k 4 * x 2 - k 5 * x 3 * x 4 + k 6 * x 5 - m * x 3,
        k 10 * x 7 - k 5 * x 3 * x 4 + k 6 * x 5 + m * (I - x 4),
        k 5 * x 3 * x 4 - k 6 * x 5 - k 7 * x 5 - m * x 5,
        k 9 * x 7 + k 7 * x 5 - k 8 * x 0 * x 6 - m * x 6,
        -k 9 * x 7 - k 10 * x 7 + k 8 * x 0 * x 6 - m * x 7] := by
  funext i
  fin_cases i <;> simp [growthField, envz_field] <;> ring

/-- **Model law** for the growth system: `x` solves `ẋ = growthField k m E I x` for all `t ≥ 0`
(derivatives within `[0, ∞)`). A hypothesis, never an axiom. -/
structure GrowthTrajectory (k : Fin 11 → ℝ) (m E I : ℝ) (x : ℝ → Fin 8 → ℝ) : Prop where
  hasDerivWithinAt : ∀ t, 0 ≤ t → HasDerivWithinAt x (growthField k m E I (x t)) (Ici 0) t

namespace GrowthTrajectory

variable {k : Fin 11 → ℝ} {m E I : ℝ} {x : ℝ → Fin 8 → ℝ}

theorem continuousOn (hx : GrowthTrajectory k m E I x) : ContinuousOn x (Ici 0) :=
  fun t ht => (hx.hasDerivWithinAt t ht).continuousWithinAt

theorem continuousOn_apply (hx : GrowthTrajectory k m E I x) (i : Fin 8) :
    ContinuousOn (fun t => x t i) (Ici 0) :=
  (continuous_apply i).comp_continuousOn hx.continuousOn

/-- Right derivative of one coordinate. -/
theorem comp (hx : GrowthTrajectory k m E I x) (i : Fin 8) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => x s i) (growthField k m E I (x t) i) (Ici t) t :=
  (hasDerivWithinAt_pi.1 (hx.hasDerivWithinAt t ht) i).mono (Ici_subset_Ici.2 ht)

end GrowthTrajectory

/-! ### Right derivative of `|u|` -/

/-- The sign used for the right derivative of `|u|` at a point with value `v` and right
derivative `d`. -/
def sgnD (v d : ℝ) : ℝ := if 0 < v then 1 else if v < 0 then -1 else if 0 ≤ d then 1 else -1

theorem sgnD_mul (v d : ℝ) : sgnD v d * v = |v| := by
  rcases lt_trichotomy v 0 with h | h | h
  · simp [sgnD, h, h.not_gt, abs_of_neg h]
  · simp [h]
  · simp [sgnD, h, abs_of_pos h]

theorem abs_sgnD_le (v d : ℝ) : |sgnD v d| ≤ 1 := by
  unfold sgnD
  split_ifs <;> simp

/-- `|u|` has right derivative `sgnD (u t) d * d` where `u` has right derivative `d`. -/
theorem hasDerivWithinAt_abs_right {u : ℝ → ℝ} {d t : ℝ} (h : HasDerivWithinAt u d (Ici t) t) :
    HasDerivWithinAt (fun s => |u s|) (sgnD (u t) d * d) (Ici t) t := by
  rcases lt_trichotomy (u t) 0 with hu | hu | hu
  · have hs : sgnD (u t) d = -1 := by simp [sgnD, hu, hu.not_gt]
    rw [hs, neg_one_mul]
    have hev : ∀ᶠ s in 𝓝[Ici t] t, u s < 0 := h.continuousWithinAt.eventually (gt_mem_nhds hu)
    exact h.neg.congr_of_eventuallyEq (hev.mono fun s hs => abs_of_neg hs) (abs_of_neg hu)
  · have hs : sgnD (u t) d * d = |d| := by
      by_cases hd : 0 ≤ d
      · simp [sgnD, hu, hd, abs_of_nonneg hd]
      · simp [sgnD, hu, hd, abs_of_neg (not_le.1 hd)]
    rw [hs, hasDerivWithinAt_iff_tendsto_slope]
    have h2 := (continuous_abs.tendsto d).comp (hasDerivWithinAt_iff_tendsto_slope.1 h)
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hts : 0 < s - t := sub_pos.2 (lt_of_le_of_ne hs.1 (Ne.symm hs.2))
    simp [slope_def_field, hu, abs_div, abs_of_pos hts]
  · have hs : sgnD (u t) d = 1 := by simp [sgnD, hu]
    rw [hs, one_mul]
    have hev : ∀ᶠ s in 𝓝[Ici t] t, 0 < u s := h.continuousWithinAt.eventually (lt_mem_nhds hu)
    exact h.congr_of_eventuallyEq (hev.mono fun s hs => abs_of_pos hs) (abs_of_pos hu)

/-! ### Comparison lemmas -/

/-- **Comparison lemma.** A nonnegative continuous function with right derivative
`f' ≤ −c f + g`, `c > 0`, `g → 0`, tends to `0`. -/
theorem tendsto_zero_of_right_deriv_le {f f' g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hcont : ContinuousOn f (Ici 0))
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici t) t)
    (hnn : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hb : ∀ t, 0 ≤ t → f' t ≤ -c * f t + g t)
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < c * ε / 2 := by positivity
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hg.eventually (Iio_mem_nhds hε2))
  set T0 := max T 0 with hT0
  have hT00 : 0 ≤ T0 := le_max_right _ _
  have hdec : Tendsto (fun t => f T0 * Real.exp (-c * (t - T0))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -c * (t - T0)) atTop atBot :=
      (tendsto_atTop_add_const_right _ (-T0) tendsto_id).const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (f T0)
  obtain ⟨T1, hT1⟩ := eventually_atTop.1 (hdec.eventually (Iio_mem_nhds (half_pos hε)))
  refine ⟨max T1 T0, fun t ht => ?_⟩
  have htT0 : T0 ≤ t := le_trans (le_max_right _ _) ht
  have key := le_gronwallBound_of_liminf_deriv_right_le (f := f) (f' := f') (δ := f T0)
    (K := -c) (ε := c * ε / 2) (a := T0) (b := t)
    (hcont.mono fun s hs => le_trans hT00 hs.1)
    (fun s hs r hr => by
      have := (hf s (le_trans hT00 hs.1)).liminf_right_slope_le hr
      simpa [slope, smul_eq_mul, vsub_eq_sub] using this)
    le_rfl
    (fun s hs => by
      have h1 := hb s (le_trans hT00 hs.1)
      have h2 : g s < c * ε / 2 := hT s (le_trans (le_max_left _ _) hs.1)
      linarith)
    t ⟨htT0, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 (by linarith : -c ≠ 0)] at key
  beta_reduce at key
  have hexp := Real.exp_pos (-c * (t - T0))
  have hd : f T0 * Real.exp (-c * (t - T0)) < ε / 2 := hT1 t (le_trans (le_max_left _ _) ht)
  have h3 : c * ε / 2 / -c * (Real.exp (-c * (t - T0)) - 1) =
      ε / 2 * (1 - Real.exp (-c * (t - T0))) := by
    field_simp
    ring
  rw [h3] at key
  have h0 := hnn t (le_trans hT00 htT0)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  nlinarith

/-- A solution of `ė = −m e` on `[0, ∞)` is `e(0) e^{−mt}`. -/
theorem eq_exp_of_right_deriv {e : ℝ → ℝ} {m : ℝ} (hcont : ContinuousOn e (Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt e (-m * e t) (Ici t) t) :
    ∀ t, 0 ≤ t → e t = e 0 * Real.exp (-m * t) := by
  intro t ht
  have hφ : ∀ s ∈ Ico 0 t,
      HasDerivWithinAt (fun s => Real.exp (m * s) * e s) 0 (Ici s) s := by
    intro s hs
    have h1 : HasDerivWithinAt (fun s => Real.exp (m * s)) (Real.exp (m * s) * (m * 1))
        (Ici s) s :=
      (((hasDerivAt_id s).const_mul m).exp).hasDerivWithinAt
    convert h1.mul (hd s hs.1) using 1
    ring
  have hc : ContinuousOn (fun s => Real.exp (m * s) * e s) (Icc 0 t) :=
    (Continuous.continuousOn (by fun_prop)).mul (hcont.mono Icc_subset_Ici_self)
  have := constant_of_has_deriv_right_zero hc hφ t ⟨ht, le_rfl⟩
  simp only [mul_zero, Real.exp_zero, one_mul] at this
  rw [← this, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
  simp

/-! ### List norms and the algebraic Dini inequalities -/

/-- Sensor list `(a, z, t, p, c, h)`: `ℓ¹` deviation. -/
def NE (x xs : Fin 8 → ℝ) : ℝ :=
  |x 0 - xs 0| + |x 1 - xs 1| + |x 2 - xs 2| + |x 3 - xs 3| + |x 5 - xs 5| + |x 7 - xs 7|

/-- Regulator list `(r, c, y, h)`: `ℓ¹` deviation. -/
def NI (x xs : Fin 8 → ℝ) : ℝ := |x 4 - xs 4| + |x 5 - xs 5| + |x 6 - xs 6| + |x 7 - xs 7|

/-- Sensor pool deviation `E_x − E_{x⋆}`. -/
def poolE (x xs : Fin 8 → ℝ) : ℝ :=
  (x 0 - xs 0) + (x 1 - xs 1) + (x 2 - xs 2) + (x 3 - xs 3) + (x 5 - xs 5) + (x 7 - xs 7)

/-- Regulator pool deviation `I_x − I_{x⋆}`. -/
def poolI (x xs : Fin 8 → ℝ) : ℝ := (x 4 - xs 4) + (x 5 - xs 5) + (x 6 - xs 6) + (x 7 - xs 7)

/-- The right derivative of `NE` along a field value `F`. -/
def DE (x xs F : Fin 8 → ℝ) : ℝ :=
  sgnD (x 0 - xs 0) (F 0) * F 0 + sgnD (x 1 - xs 1) (F 1) * F 1 +
    sgnD (x 2 - xs 2) (F 2) * F 2 + sgnD (x 3 - xs 3) (F 3) * F 3 +
    sgnD (x 5 - xs 5) (F 5) * F 5 + sgnD (x 7 - xs 7) (F 7) * F 7

/-- The right derivative of `NI` along a field value `F`. -/
def DI (x xs F : Fin 8 → ℝ) : ℝ :=
  sgnD (x 4 - xs 4) (F 4) * F 4 + sgnD (x 5 - xs 5) (F 5) * F 5 +
    sgnD (x 6 - xs 6) (F 6) * F 6 + sgnD (x 7 - xs 7) (F 7) * F 7

/-- A transition `i → j` at rate `κ ≥ 0` does not increase the `ℓ¹` norm. -/
theorem trans_le {κ si sj d : ℝ} (hκ : 0 ≤ κ) (hi : si * d = |d|) (hj : |sj| ≤ 1) :
    κ * d * (sj - si) ≤ 0 := by
  have h : sj * d ≤ |d| := by
    have := abs_mul sj d
    have := le_abs_self (sj * d)
    nlinarith [abs_nonneg d, abs_nonneg sj]
  have : d * (sj - si) ≤ 0 := by nlinarith
  nlinarith

/-- A transition with a variable rate contributes at most `2κ|d|`. -/
theorem src_le {κ si sj d : ℝ} (hκ : 0 ≤ κ) (hi : |si| ≤ 1) (hj : |sj| ≤ 1) :
    κ * d * (sj - si) ≤ 2 * κ * |d| := by
  have h : |d * (sj - si)| ≤ 2 * |d| := by
    rw [abs_mul]
    have : |sj - si| ≤ 2 := (abs_sub _ _).trans (by linarith)
    nlinarith [abs_nonneg d]
  have := le_abs_self (d * (sj - si))
  nlinarith

theorem steady_eqs {k : Fin 11 → ℝ} {m E I : ℝ} {xs : Fin 8 → ℝ} (h : Steady k m E I xs) :
    ∀ i, growthField k m E I xs i = 0 := fun i => h i

/-- Algebraic core of the sensor inequality, for any signs `σ` adapted to `x − x⋆`. -/
theorem sensor_alg {k : Fin 11 → ℝ} {m E I : ℝ} {x xs σ : Fin 8 → ℝ} (hk : ∀ i, 0 ≤ k i)
    (hxs : Steady k m E I xs) (hp : 0 ≤ xs 3) (ha : 0 ≤ xs 0) (hr : 0 ≤ x 4) (hy : 0 ≤ x 6)
    (hs : ∀ i, σ i * (x i - xs i) = |x i - xs i|) (hb : ∀ i, |σ i| ≤ 1) :
    σ 0 * growthField k m E I x 0 + σ 1 * growthField k m E I x 1 +
        σ 2 * growthField k m E I x 2 + σ 3 * growthField k m E I x 3 +
        σ 5 * growthField k m E I x 5 + σ 7 * growthField k m E I x 7 ≤
      -m * NE x xs + 2 * k 5 * xs 3 * |x 4 - xs 4| + 2 * k 8 * xs 0 * |x 6 - xs 6| := by
  have e := steady_eqs hxs
  rw [growthField_eq] at e
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e5 := e 5; have e7 := e 7
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, neg_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2 e3 e5 e7
  unfold NE
  simp only [Fin.isValue, growthField_eq, Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ge_iff_le]
  have t1 := trans_le (hk 0) (hs 0) (hb 1)
  have t2 := trans_le (hk 1) (hs 1) (hb 0)
  have t3 := trans_le (hk 2) (hs 1) (hb 2)
  have t4 := trans_le (hk 3) (hs 2) (hb 1)
  have t5 := trans_le (hk 4) (hs 2) (hb 3)
  have t6 := trans_le (mul_nonneg (hk 5) hr) (hs 3) (hb 5)
  have t7 := trans_le (hk 6) (hs 5) (hb 3)
  have t8 := trans_le (hk 7) (hs 5) (hb 1)
  have t9 := trans_le (mul_nonneg (hk 8) hy) (hs 0) (hb 7)
  have t10 := trans_le (add_nonneg (hk 9) (hk 10)) (hs 7) (hb 0)
  have u1 := src_le (d := x 4 - xs 4) (mul_nonneg (hk 5) hp) (hb 3) (hb 5)
  have u2 := src_le (d := x 6 - xs 6) (mul_nonneg (hk 8) ha) (hb 0) (hb 7)
  have z0 := mul_eq_zero_of_right (σ 0) e0; have z1 := mul_eq_zero_of_right (σ 1) e1
  have z2 := mul_eq_zero_of_right (σ 2) e2; have z3 := mul_eq_zero_of_right (σ 3) e3
  have z5 := mul_eq_zero_of_right (σ 5) e5; have z7 := mul_eq_zero_of_right (σ 7) e7
  have hm : ∀ i, m * (σ i * (x i - xs i)) = m * |x i - xs i| := fun _ => by rw [hs]
  have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3; have h5 := hm 5
  have h7 := hm 7
  linarith

/-- Algebraic core of the regulator inequality. -/
theorem regulator_alg {k : Fin 11 → ℝ} {m E I : ℝ} {x xs σ : Fin 8 → ℝ} (hk : ∀ i, 0 ≤ k i)
    (hxs : Steady k m E I xs) (hr : 0 ≤ xs 4) (hy : 0 ≤ xs 6) (hp : 0 ≤ x 3) (ha : 0 ≤ x 0)
    (hs : ∀ i, σ i * (x i - xs i) = |x i - xs i|) (hb : ∀ i, |σ i| ≤ 1) :
    σ 4 * growthField k m E I x 4 + σ 5 * growthField k m E I x 5 +
        σ 6 * growthField k m E I x 6 + σ 7 * growthField k m E I x 7 ≤
      -m * NI x xs + 2 * k 5 * xs 4 * |x 3 - xs 3| + 2 * k 8 * xs 6 * |x 0 - xs 0| := by
  have e := steady_eqs hxs
  rw [growthField_eq] at e
  have e4 := e 4; have e5 := e 5; have e6 := e 6; have e7 := e 7
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, neg_mul,
      Matrix.cons_val] at e4 e5 e6 e7
  unfold NI
  simp only [Fin.isValue, growthField_eq, Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul,
      Matrix.cons_val, ge_iff_le]
  have t1 := trans_le (mul_nonneg (hk 5) hp) (hs 4) (hb 5)
  have t2 := trans_le (hk 6) (hs 5) (hb 4)
  have t3 := trans_le (hk 7) (hs 5) (hb 6)
  have t4 := trans_le (mul_nonneg (hk 8) ha) (hs 6) (hb 7)
  have t5 := trans_le (hk 9) (hs 7) (hb 6)
  have t6 := trans_le (hk 10) (hs 7) (hb 4)
  have u1 := src_le (d := x 3 - xs 3) (mul_nonneg (hk 5) hr) (hb 4) (hb 5)
  have u2 := src_le (d := x 0 - xs 0) (mul_nonneg (hk 8) hy) (hb 6) (hb 7)
  have z4 := mul_eq_zero_of_right (σ 4) e4; have z5 := mul_eq_zero_of_right (σ 5) e5
  have z6 := mul_eq_zero_of_right (σ 6) e6; have z7 := mul_eq_zero_of_right (σ 7) e7
  have hm : ∀ i, m * (σ i * (x i - xs i)) = m * |x i - xs i| := fun _ => by rw [hs]
  have h4 := hm 4; have h5 := hm 5; have h6 := hm 6; have h7 := hm 7
  linarith

/-- **Sensor Dini inequality**: `D⁺N_E ≤ −m N_E + 2k₆p⋆|δr| + 2k₉a⋆|δy|`. -/
theorem sensor_ineq {k : Fin 11 → ℝ} {m E I : ℝ} {x xs : Fin 8 → ℝ} (hk : ∀ i, 0 ≤ k i)
    (hxs : Steady k m E I xs) (hp : 0 ≤ xs 3) (ha : 0 ≤ xs 0) (hr : 0 ≤ x 4) (hy : 0 ≤ x 6) :
    DE x xs (growthField k m E I x) ≤
      -m * NE x xs + 2 * k 5 * xs 3 * |x 4 - xs 4| + 2 * k 8 * xs 0 * |x 6 - xs 6| :=
  sensor_alg (σ := fun i => sgnD (x i - xs i) (growthField k m E I x i)) hk hxs hp ha hr hy
    (fun _ => sgnD_mul _ _) (fun _ => abs_sgnD_le _ _)

/-- **Regulator Dini inequality**: `D⁺N_I ≤ −m N_I + 2k₆r⋆|δp| + 2k₉y⋆|δa|`. -/
theorem regulator_ineq {k : Fin 11 → ℝ} {m E I : ℝ} {x xs : Fin 8 → ℝ} (hk : ∀ i, 0 ≤ k i)
    (hxs : Steady k m E I xs) (hr : 0 ≤ xs 4) (hy : 0 ≤ xs 6) (hp : 0 ≤ x 3) (ha : 0 ≤ x 0) :
    DI x xs (growthField k m E I x) ≤
      -m * NI x xs + 2 * k 5 * xs 4 * |x 3 - xs 3| + 2 * k 8 * xs 6 * |x 0 - xs 0| :=
  regulator_alg (σ := fun i => sgnD (x i - xs i) (growthField k m E I x i)) hk hxs hr hy hp ha
    (fun _ => sgnD_mul _ _) (fun _ => abs_sgnD_le _ _)


/-! ### Pools -/

/-- `|a| ≤ |e| + |b| + |c| + |d|` when `a + b + c + d = e`. -/
theorem abs_le_of_sum4 {a b c d e : ℝ} (h : a + b + c + d = e) :
    |a| ≤ |e| + |b| + |c| + |d| := by
  refine abs_le.2 ⟨?_, ?_⟩ <;>
    linarith [le_abs_self e, neg_abs_le e, le_abs_self b, neg_abs_le b, le_abs_self c,
      neg_abs_le c, le_abs_self d, neg_abs_le d]

/-- `|a| ≤ |e| + |b| + |c| + |d| + |f| + |g|` when `a + b + c + d + f + g = e`. -/
theorem abs_le_of_sum6 {a b c d f g e : ℝ} (h : a + b + c + d + f + g = e) :
    |a| ≤ |e| + |b| + |c| + |d| + |f| + |g| := by
  refine abs_le.2 ⟨?_, ?_⟩ <;>
    linarith [le_abs_self e, neg_abs_le e, le_abs_self b, neg_abs_le b, le_abs_self c,
      neg_abs_le c, le_abs_self d, neg_abs_le d, le_abs_self f, neg_abs_le f, le_abs_self g,
      neg_abs_le g]

/-- On a steady state the sensor pool equals `E`. -/
theorem steady_poolE {k : Fin 11 → ℝ} {m E I : ℝ} {xs : Fin 8 → ℝ} (hm : m ≠ 0)
    (hxs : Steady k m E I xs) : E = xs 0 + xs 1 + xs 2 + xs 3 + xs 5 + xs 7 := by
  have e := steady_eqs hxs
  rw [growthField_eq] at e
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e5 := e 5; have e7 := e 7
  simp at e0 e1 e2 e3 e5 e7
  apply mul_left_cancel₀ hm
  linear_combination e0 + e1 + e2 + e3 + e5 + e7

/-- On a steady state the regulator pool equals `I`. -/
theorem steady_poolI {k : Fin 11 → ℝ} {m E I : ℝ} {xs : Fin 8 → ℝ} (hm : m ≠ 0)
    (hxs : Steady k m E I xs) : I = xs 4 + xs 5 + xs 6 + xs 7 := by
  have e := steady_eqs hxs
  rw [growthField_eq] at e
  have e4 := e 4; have e5 := e 5; have e6 := e 6; have e7 := e 7
  simp at e4 e5 e6 e7
  apply mul_left_cancel₀ hm
  linear_combination e4 + e5 + e6 + e7

theorem field_poolE {k : Fin 11 → ℝ} {m E I : ℝ} {xs : Fin 8 → ℝ} (hm : m ≠ 0)
    (hxs : Steady k m E I xs) (x : Fin 8 → ℝ) :
    growthField k m E I x 0 + growthField k m E I x 1 + growthField k m E I x 2 +
      growthField k m E I x 3 + growthField k m E I x 5 + growthField k m E I x 7 =
      -m * poolE x xs := by
  have hE := steady_poolE hm hxs
  simp [growthField_eq, poolE]
  linear_combination m * hE

theorem field_poolI {k : Fin 11 → ℝ} {m E I : ℝ} {xs : Fin 8 → ℝ} (hm : m ≠ 0)
    (hxs : Steady k m E I xs) (x : Fin 8 → ℝ) :
    growthField k m E I x 4 + growthField k m E I x 5 + growthField k m E I x 6 +
      growthField k m E I x 7 = -m * poolI x xs := by
  have hI := steady_poolI hm hxs
  simp [growthField_eq, poolI]
  linear_combination m * hI

/-- A solution of `ė = −m e`, `m > 0`, tends to `0`. -/
theorem tendsto_of_decay {e : ℝ → ℝ} {m : ℝ} (hm : 0 < m) (hcont : ContinuousOn e (Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt e (-m * e t) (Ici t) t) : Tendsto e atTop (𝓝 0) := by
  have h := eq_exp_of_right_deriv hcont hd
  have h1 : Tendsto (fun t : ℝ => -m * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by linarith)
  have h2 : Tendsto (fun t => e 0 * Real.exp (-m * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (e 0)
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (h t ht).symm

namespace GrowthTrajectory

variable {k : Fin 11 → ℝ} {m E I : ℝ} {x : ℝ → Fin 8 → ℝ}

theorem hasDerivWithinAt_poolE (hx : GrowthTrajectory k m E I x) {xs : Fin 8 → ℝ} (hm : m ≠ 0)
    (hxs : Steady k m E I xs) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => poolE (x s) xs) (-m * poolE (x t) xs) (Ici t) t := by
  rw [← field_poolE hm hxs]
  unfold poolE
  exact (((((hx.comp 0 ht).sub_const _).add ((hx.comp 1 ht).sub_const _)).add
    ((hx.comp 2 ht).sub_const _)).add ((hx.comp 3 ht).sub_const _)).add
    ((hx.comp 5 ht).sub_const _) |>.add ((hx.comp 7 ht).sub_const _)

theorem hasDerivWithinAt_poolI (hx : GrowthTrajectory k m E I x) {xs : Fin 8 → ℝ} (hm : m ≠ 0)
    (hxs : Steady k m E I xs) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => poolI (x s) xs) (-m * poolI (x t) xs) (Ici t) t := by
  rw [← field_poolI hm hxs]
  unfold poolI
  exact ((((hx.comp 4 ht).sub_const _).add ((hx.comp 5 ht).sub_const _)).add
    ((hx.comp 6 ht).sub_const _)).add ((hx.comp 7 ht).sub_const _)

theorem continuousOn_poolE (hx : GrowthTrajectory k m E I x) (xs : Fin 8 → ℝ) :
    ContinuousOn (fun s => poolE (x s) xs) (Ici 0) := by
  have h := hx.continuousOn_apply
  unfold poolE
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 5; have := h 7
  fun_prop

theorem continuousOn_poolI (hx : GrowthTrajectory k m E I x) (xs : Fin 8 → ℝ) :
    ContinuousOn (fun s => poolI (x s) xs) (Ici 0) := by
  have h := hx.continuousOn_apply
  unfold poolI
  have := h 4; have := h 5; have := h 6; have := h 7
  fun_prop

/-- **The pools converge**: `E_x(t) − E → 0`. -/
theorem tendsto_poolE (hx : GrowthTrajectory k m E I x) {xs : Fin 8 → ℝ} (hm : 0 < m)
    (hxs : Steady k m E I xs) : Tendsto (fun t => poolE (x t) xs) atTop (𝓝 0) :=
  tendsto_of_decay hm (hx.continuousOn_poolE xs)
    fun _ ht => hx.hasDerivWithinAt_poolE hm.ne' hxs ht

/-- **The pools converge**: `I_x(t) − I → 0`. -/
theorem tendsto_poolI (hx : GrowthTrajectory k m E I x) {xs : Fin 8 → ℝ} (hm : 0 < m)
    (hxs : Steady k m E I xs) : Tendsto (fun t => poolI (x t) xs) atTop (𝓝 0) :=
  tendsto_of_decay hm (hx.continuousOn_poolI xs)
    fun _ ht => hx.hasDerivWithinAt_poolI hm.ne' hxs ht

theorem hasDerivWithinAt_abs (hx : GrowthTrajectory k m E I x) (xs : Fin 8 → ℝ) (i : Fin 8)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => |x s i - xs i|)
      (sgnD (x t i - xs i) (growthField k m E I (x t) i) * growthField k m E I (x t) i)
      (Ici t) t :=
  hasDerivWithinAt_abs_right ((hx.comp i ht).sub_const _)

theorem hasDerivWithinAt_NE (hx : GrowthTrajectory k m E I x) (xs : Fin 8 → ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => NE (x s) xs) (DE (x t) xs (growthField k m E I (x t)))
      (Ici t) t := by
  unfold NE DE
  exact (((((hx.hasDerivWithinAt_abs xs 0 ht).add (hx.hasDerivWithinAt_abs xs 1 ht)).add
    (hx.hasDerivWithinAt_abs xs 2 ht)).add (hx.hasDerivWithinAt_abs xs 3 ht)).add
    (hx.hasDerivWithinAt_abs xs 5 ht)).add (hx.hasDerivWithinAt_abs xs 7 ht)

theorem hasDerivWithinAt_NI (hx : GrowthTrajectory k m E I x) (xs : Fin 8 → ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => NI (x s) xs) (DI (x t) xs (growthField k m E I (x t)))
      (Ici t) t := by
  unfold NI DI
  exact ((((hx.hasDerivWithinAt_abs xs 4 ht).add (hx.hasDerivWithinAt_abs xs 5 ht)).add
    (hx.hasDerivWithinAt_abs xs 6 ht)).add (hx.hasDerivWithinAt_abs xs 7 ht))

theorem continuousOn_NE (hx : GrowthTrajectory k m E I x) (xs : Fin 8 → ℝ) :
    ContinuousOn (fun s => NE (x s) xs) (Ici 0) := by
  have h := hx.continuousOn_apply
  unfold NE
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 5; have := h 7
  fun_prop

theorem continuousOn_NI (hx : GrowthTrajectory k m E I x) (xs : Fin 8 → ℝ) :
    ContinuousOn (fun s => NI (x s) xs) (Ici 0) := by
  have h := hx.continuousOn_apply
  unfold NI
  have := h 4; have := h 5; have := h 6; have := h 7
  fun_prop

end GrowthTrajectory

/-! ### The Metzler comparison -/

/-- Positive weights for the Metzler matrix `[[−m, α], [β, −m]]` when `m² > αβ`:
`wᵀM ≤ −c wᵀ`. -/
theorem metzler_weights {m α β : ℝ} (hm : 0 < m) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : α * β < m ^ 2) :
    ∃ wE wI c : ℝ, 0 < wE ∧ 0 < wI ∧ 0 < c ∧ β * wI ≤ (m - c) * wE ∧
      α * wE ≤ (m - c) * wI := by
  set μ := (m ^ 2 + α * β) / (2 * m) with hμ
  have hμ0 : 0 < μ := by positivity
  have hμm : μ < m := by
    rw [hμ, div_lt_iff₀ (by positivity)]
    nlinarith
  have hd : μ ^ 2 - α * β = ((m ^ 2 - α * β) / (2 * m)) ^ 2 := by
    rw [hμ]
    field_simp
    ring
  have hd0 : 0 < μ ^ 2 - α * β := by
    rw [hd]
    have : 0 < m ^ 2 - α * β := by linarith
    positivity
  have hw : 0 < α + (μ ^ 2 - α * β) / (β + 1) :=
    add_pos_of_nonneg_of_pos hα (div_pos hd0 (by linarith))
  refine ⟨μ, α + (μ ^ 2 - α * β) / (β + 1), m - μ, hμ0, hw, by linarith, ?_, ?_⟩
  · rw [sub_sub_cancel]
    have : β * ((μ ^ 2 - α * β) / (β + 1)) ≤ μ ^ 2 - α * β := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    nlinarith
  · rw [sub_sub_cancel]
    have : 0 ≤ (μ ^ 2 - α * β) / (β + 1) := by positivity
    nlinarith

/-! ### The contraction theorem -/

theorem abs_le_NE_NI (x xs : Fin 8 → ℝ) (i : Fin 8) : |x i - xs i| ≤ NE x xs + NI x xs := by
  have := abs_nonneg (x 0 - xs 0); have := abs_nonneg (x 1 - xs 1)
  have := abs_nonneg (x 2 - xs 2); have := abs_nonneg (x 3 - xs 3)
  have := abs_nonneg (x 4 - xs 4); have := abs_nonneg (x 5 - xs 5)
  have := abs_nonneg (x 6 - xs 6); have := abs_nonneg (x 7 - xs 7)
  unfold NE NI
  fin_cases i <;> simp <;> linarith

/-- **Contraction condition for global convergence (paper Prop. 9.4).** Let all rates be
positive, `m > 0`, and let `x⋆` be a positive equilibrium of the growth system. If
`m² > (k₆p⋆ + k₉a⋆)(k₆r⋆ + k₉y⋆)`, every trajectory that stays nonnegative converges to `x⋆`. -/
theorem contraction {k : Fin 11 → ℝ} {m E I : ℝ} (hk : ∀ i, 0 < k i) (hm : 0 < m)
    {xs : Fin 8 → ℝ} (hxs : PositiveSteady k m E I xs)
    (hcond : (k 5 * xs 3 + k 8 * xs 0) * (k 5 * xs 4 + k 8 * xs 6) < m ^ 2)
    {x : ℝ → Fin 8 → ℝ} (hx : GrowthTrajectory k m E I x)
    (hnn : ∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i) : Tendsto x atTop (𝓝 xs) := by
  have hk0 : ∀ i, 0 ≤ k i := fun i => (hk i).le
  have hxp : ∀ i, 0 ≤ xs i := fun i => (hxs.1 i).le
  have hα : 0 ≤ k 5 * xs 3 + k 8 * xs 0 := by
    have := hk0 5; have := hk0 8; have := hxp 3; have := hxp 0; positivity
  have hβ : 0 ≤ k 5 * xs 4 + k 8 * xs 6 := by
    have := hk0 5; have := hk0 8; have := hxp 4; have := hxp 6; positivity
  obtain ⟨wE, wI, c, hwE, hwI, hc, h1, h2⟩ := metzler_weights hm hα hβ hcond
  set α := k 5 * xs 3 + k 8 * xs 0 with hαdef
  set β := k 5 * xs 4 + k 8 * xs 6 with hβdef
  have hpE := hx.tendsto_poolE hm hxs.2
  have hpI := hx.tendsto_poolI hm hxs.2
  have hg : Tendsto (fun t => wE * α * |poolI (x t) xs| + wI * β * |poolE (x t) xs|) atTop
      (𝓝 0) := by
    simpa using ((hpI.abs).const_mul (wE * α)).add ((hpE.abs).const_mul (wI * β))
  have hf := tendsto_zero_of_right_deriv_le (f := fun t => wE * NE (x t) xs + wI * NI (x t) xs)
    (f' := fun t => wE * DE (x t) xs (growthField k m E I (x t)) +
      wI * DI (x t) xs (growthField k m E I (x t))) hc
    (((hx.continuousOn_NE xs).const_smul wE).add ((hx.continuousOn_NI xs).const_smul wI))
    (fun t ht => ((hx.hasDerivWithinAt_NE xs ht).const_mul wE).add
      ((hx.hasDerivWithinAt_NI xs ht).const_mul wI))
    (fun t _ => by unfold NE NI; positivity)
    (fun t ht => by
      have hS := sensor_ineq (x := x t) hk0 hxs.2 (hxp 3) (hxp 0) (hnn t ht 4) (hnn t ht 6)
      have hR := regulator_ineq (x := x t) hk0 hxs.2 (hxp 4) (hxp 6) (hnn t ht 3) (hnn t ht 0)
      have r4 := abs_le_of_sum4 (a := x t 4 - xs 4) (b := x t 5 - xs 5) (c := x t 6 - xs 6)
        (d := x t 7 - xs 7) (e := poolI (x t) xs) (by unfold poolI; ring)
      have r6 := abs_le_of_sum4 (a := x t 6 - xs 6) (b := x t 4 - xs 4) (c := x t 5 - xs 5)
        (d := x t 7 - xs 7) (e := poolI (x t) xs) (by unfold poolI; ring)
      have r3 := abs_le_of_sum6 (a := x t 3 - xs 3) (b := x t 0 - xs 0) (c := x t 1 - xs 1)
        (d := x t 2 - xs 2) (f := x t 5 - xs 5) (g := x t 7 - xs 7) (e := poolE (x t) xs)
        (by unfold poolE; ring)
      have r0 := abs_le_of_sum6 (a := x t 0 - xs 0) (b := x t 1 - xs 1) (c := x t 2 - xs 2)
        (d := x t 3 - xs 3) (f := x t 5 - xs 5) (g := x t 7 - xs 7) (e := poolE (x t) xs)
        (by unfold poolE; ring)
      have hNE : 0 ≤ NE (x t) xs := by unfold NE; positivity
      have hNI : 0 ≤ NI (x t) xs := by unfold NI; positivity
      -- `D⁺N_E ≤ −m N_E + α (N_I + |pool_I|)` and `D⁺N_I ≤ −m N_I + β (N_E + |pool_E|)`
      have hS' : DE (x t) xs (growthField k m E I (x t)) ≤
          -m * NE (x t) xs + α * (NI (x t) xs + |poolI (x t) xs|) := by
        have := hk0 5; have := hk0 8; have := hxp 3; have := hxp 0
        have a1 : 2 * k 5 * xs 3 * |x t 4 - xs 4| ≤
            k 5 * xs 3 * (NI (x t) xs + |poolI (x t) xs|) := by
          have : 2 * |x t 4 - xs 4| ≤ NI (x t) xs + |poolI (x t) xs| := by unfold NI; linarith
          have h0 : 0 ≤ k 5 * xs 3 := by positivity
          nlinarith
        have a2 : 2 * k 8 * xs 0 * |x t 6 - xs 6| ≤
            k 8 * xs 0 * (NI (x t) xs + |poolI (x t) xs|) := by
          have : 2 * |x t 6 - xs 6| ≤ NI (x t) xs + |poolI (x t) xs| := by unfold NI; linarith
          have h0 : 0 ≤ k 8 * xs 0 := by positivity
          nlinarith
        rw [hαdef]
        linarith
      have hR' : DI (x t) xs (growthField k m E I (x t)) ≤
          -m * NI (x t) xs + β * (NE (x t) xs + |poolE (x t) xs|) := by
        have := hk0 5; have := hk0 8; have := hxp 4; have := hxp 6
        have a1 : 2 * k 5 * xs 4 * |x t 3 - xs 3| ≤
            k 5 * xs 4 * (NE (x t) xs + |poolE (x t) xs|) := by
          have : 2 * |x t 3 - xs 3| ≤ NE (x t) xs + |poolE (x t) xs| := by unfold NE; linarith
          have h0 : 0 ≤ k 5 * xs 4 := by positivity
          nlinarith
        have a2 : 2 * k 8 * xs 6 * |x t 0 - xs 0| ≤
            k 8 * xs 6 * (NE (x t) xs + |poolE (x t) xs|) := by
          have : 2 * |x t 0 - xs 0| ≤ NE (x t) xs + |poolE (x t) xs| := by unfold NE; linarith
          have h0 : 0 ≤ k 8 * xs 6 := by positivity
          nlinarith
        rw [hβdef]
        linarith
      have m1 : (β * wI - m * wE) * NE (x t) xs ≤ -c * wE * NE (x t) xs :=
        mul_le_mul_of_nonneg_right (by linarith) hNE
      have m2 : (α * wE - m * wI) * NI (x t) xs ≤ -c * wI * NI (x t) xs :=
        mul_le_mul_of_nonneg_right (by linarith) hNI
      have m3 := mul_le_mul_of_nonneg_left hS' hwE.le
      have m4 := mul_le_mul_of_nonneg_left hR' hwI.le
      linarith)
    hg
  -- each coordinate is controlled by the weighted norm
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_
    (by simpa using hf.mul_const (1 / wE + 1 / wI))
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hNE : 0 ≤ NE (x t) xs := by unfold NE; positivity
  have hNI : 0 ≤ NI (x t) xs := by unfold NI; positivity
  have hb : ‖x t i - xs i‖ ≤ NE (x t) xs + NI (x t) xs := by
    rw [Real.norm_eq_abs]
    exact abs_le_NE_NI (x t) xs i
  have e1 : NE (x t) xs ≤ (wE * NE (x t) xs + wI * NI (x t) xs) * (1 / wE) := by
    rw [mul_one_div, le_div_iff₀ hwE]
    have := mul_nonneg hwI.le hNI
    linarith
  have e2 : NI (x t) xs ≤ (wE * NE (x t) xs + wI * NI (x t) xs) * (1 / wI) := by
    rw [mul_one_div, le_div_iff₀ hwI]
    have := mul_nonneg hwE.le hNE
    linarith
  have e3 := mul_add (wE * NE (x t) xs + wI * NI (x t) xs) (1 / wE) (1 / wI)
  simp only [one_div] at e1 e2 e3
  linarith


end LeanTheory.CRN.Design.Growth
