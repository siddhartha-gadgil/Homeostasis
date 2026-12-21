/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZAverage

/-! # Coercivity under errors in the four limiting derivative rows

Compactify the frequency by homogeneous coordinates, keeping the equations at infinity.
A positive penalty on squared residuals then suffices uniformly across all frequencies.
-/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Phase

/-- A quadratic penalty suffices on a compact parameter space when the
unpenalized form is positive on the zero set of the squared residual. -/
theorem penalty {X : Type*} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    (hne : K.Nonempty) {q R : X → ℝ} (hq : Continuous q) (hr : Continuous R)
    (hn : ∀ z, 0 ≤ R z) (hp : ∀ z ∈ K, R z = 0 → 0 < q z) :
    ∃ ε M : ℝ, 0 < ε ∧ 0 < M ∧ ∀ z ∈ K, ε ≤ q z + M * R z := by
  obtain ⟨a, ha, hmin⟩ := hk.exists_isMinOn hne (hq.max hr).continuousOn
  obtain ⟨b, hb, hlow⟩ := hk.exists_isMinOn hne hq.continuousOn
  let ε := max (q a) (R a)
  have he : 0 < ε := by
    rcases (hn a).eq_or_lt with h | h
    · exact lt_max_of_lt_left (hp a ha h.symm)
    · exact lt_max_of_lt_right h
  let M := 1 + |q b| / ε
  have hm : 0 < M := by unfold M; positivity
  refine ⟨ε, M, he, hm, fun z hz => ?_⟩
  have h : ε ≤ max (q z) (R z) := hmin hz
  rcases le_max_iff.mp h with h | h
  · exact h.trans (le_add_of_nonneg_right (mul_nonneg hm.le (hn z)))
  · have heq : M * ε = ε + |q b| := by
      unfold M
      rw [add_mul, one_mul, div_mul_cancel₀ _ he.ne']
    have hl : q b ≤ q z := hlow hz
    linarith [neg_le_abs (q b), mul_le_mul_of_nonneg_left h hm.le]

/-- Input and the four amplitudes t, p+c, c, u. -/
abbrev Signals := ℂ × ℂ × ℂ × ℂ × ℂ

/-- Supply minus a quarter of the input energy. -/
def supply (z : Signals) : ℝ :=
  pair (z.1 - z.2.2.2.2) z.1 - Complex.normSq z.1 / 4

/-- Homogeneous frequency rows. The affine chart is p = (1, ω). -/
def rows (C D F g v U J O r : ℝ) (p : ℝ × ℝ) (z : Signals) : ℂ × ℂ × ℂ × ℂ :=
  let (x, t, w, c, u) := z
  let s := (p.2 : ℂ) * Complex.I
  (s * t + p.1 * ((C + D + F : ℂ) * t + C * (x + w)),
   s * w - p.1 * (F * t - J * c),
   s * c + p.1 * ((g + v + U + J : ℂ) * c - g * w + v * u),
   s * (u + O * r * x) - p.1 * (J * c - O * x))

/-- Scaling of the supply. -/
theorem supply_scale (a : ℝ) (z : Signals) : supply (a • z) = a ^ 2 * supply z := by
  simp [supply, pair, Complex.real_smul, Complex.normSq_apply]
  ring

/-- Bilinearity under simultaneous real scaling. -/
theorem rows_scale (C D F g v U J O r a b : ℝ) (p : ℝ × ℝ) (z : Signals) :
    rows C D F g v U J O r (a • p) (b • z) = (a * b) • rows C D F g v U J O r p z := by
  simp only [rows, Prod.smul_snd, smul_eq_mul, Complex.ofReal_mul, Prod.smul_fst,
    Complex.real_smul, Prod.smul_mk, smul_add, Prod.ext_iff]
  exact ⟨by ring, by ring, by ring, by ring⟩


/-- A nonzero exact mode at a finite frequency has nonzero input. -/
theorem finite_supply (C D F g v U J O r ω : ℝ)
    (hc : 0 < C) (hd : 0 < D) (hf : 0 < F) (hg : 0 < g)
    (hv : 0 < v) (hu : 0 < U) (hj : 0 < J) (ho : 0 ≤ O) (hr : 0 ≤ r)
    (z : Signals) (hz : z ≠ 0) (he : rows C D F g v U J O r (1, ω) z = 0) :
    0 < supply z := by
  obtain ⟨x, t, w, c, u⟩ := z
  simp only [rows, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Complex.ofReal_one,
    one_mul] at he
  obtain ⟨et, ew, ec, eu⟩ := he
  let s := (ω : ℂ) * Complex.I
  have ht : (s + (C + D + F)) * t = -C * (x + w) := by
    unfold s
    linear_combination et
  have hw : s * w = F * t - J * c := sub_eq_zero.mp ew
  have hcc : (s + (g + v + U + J)) * c = g * w - v * u := by
    unfold s
    linear_combination ec
  have huu : s * u = J * c - O * (1 + s * r) * x := by
    unfold s
    linear_combination eu
  have hx : x ≠ 0 := by
    intro h
    subst x
    have eq := eliminate s C D F g v U J O r 0 t w c u ht hw hcc huu
    have hn := (frequency C D F g v U J O r ω hc hd hf hg hv hu hj ho hr).1
    push_cast at hn
    dsimp only at eq
    rw [mul_zero, zero_sub, mul_neg, neg_eq_zero] at eq
    have uu : u = 0 := (mul_eq_zero.mp eq).resolve_left hn
    subst u
    have cc : c = 0 := by
      simpa [Complex.ofReal_ne_zero.mpr hj.ne', eq_comm] using huu
    subst c
    have ww : w = 0 := by
      simpa [Complex.ofReal_ne_zero.mpr hg.ne', eq_comm] using hcc
    subst w
    have tt : t = 0 := by
      simpa [Complex.ofReal_ne_zero.mpr hf.ne', eq_comm] using hw
    exact hz (by rw [tt]; rfl)
  have h := dissipation C D F g v U J O r ω hc hd hf hg hv hu hj ho hr
    x t w c u ht hw hcc huu
  dsimp only [supply]
  linarith [Complex.normSq_pos.mpr hx]


/-- The point at infinity forces u = -O r x and all other internal rows to vanish. -/
theorem positive_supply (C D F g v U J O r : ℝ)
    (hc : 0 < C) (hd : 0 < D) (hf : 0 < F) (hg : 0 < g)
    (hv : 0 < v) (hu : 0 < U) (hj : 0 < J) (ho : 0 ≤ O) (hr : 0 ≤ r)
    (p : ℝ × ℝ) (z : Signals) (hp : p ≠ 0) (hz : z ≠ 0)
    (he : rows C D F g v U J O r p z = 0) : 0 < supply z := by
  obtain ⟨a, b⟩ := p
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := fun h => hp (by rw [h]; rfl)
    obtain ⟨x, t, w, c, u⟩ := z
    simp only [rows, Complex.ofReal_zero, zero_mul, add_zero, sub_zero, Prod.ext_iff,
      Prod.fst_zero, mul_eq_zero, Complex.ofReal_ne_zero.mpr hb, Complex.I_ne_zero,
      or_self, false_or, Prod.snd_zero] at he
    obtain ⟨rfl, rfl, rfl, eu⟩ := he
    rw [eq_neg_of_add_eq_zero_left eu] at hz ⊢
    have hx : x ≠ 0 := fun h => hz (by simp [h, Prod.ext_iff])
    have eq : supply (x, 0, 0, 0, -(↑O * ↑r * x)) =
        (3 / 4 + O * r) * Complex.normSq x := by
      simp [supply, pair, Complex.normSq_apply]
      ring
    rw [eq]
    exact mul_pos (by positivity) (Complex.normSq_pos.mpr hx)
  · apply finite_supply C D F g v U J O r (b / a) hc hd hf hg hv hu hj ho hr z hz
    have hh := rows_scale C D F g v U J O r a⁻¹ 1 (a, b) z
    rw [he, smul_zero, one_smul] at hh
    simpa [Prod.smul_mk, inv_mul_cancel₀ ha, div_eq_mul_inv, mul_comm] using hh

/-- Uniform coercivity on the two unit spheres. -/
theorem sphere_bound (C D F g v U J O r : ℝ)
    (hc : 0 < C) (hd : 0 < D) (hf : 0 < F) (hg : 0 < g)
    (hv : 0 < v) (hu : 0 < U) (hj : 0 < J) (ho : 0 ≤ O) (hr : 0 ≤ r) :
    ∃ ε M : ℝ, 0 < ε ∧ 0 < M ∧ ∀ p : ℝ × ℝ, ∀ z : Signals, ‖p‖ = 1 → ‖z‖ = 1 →
      ε ≤ supply z + M * ‖rows C D F g v U J O r p z‖ ^ 2 := by
  have hk := (isCompact_sphere (0 : ℝ × ℝ) 1).prod (isCompact_sphere (0 : Signals) 1)
  have hn : (Metric.sphere (0 : ℝ × ℝ) 1 ×ˢ Metric.sphere (0 : Signals) 1).Nonempty :=
    ⟨((1, 0), 1, 0, 0, 0, 0), by simp [Prod.norm_def]⟩
  let R := fun y : (ℝ × ℝ) × Signals => ‖rows C D F g v U J O r y.1 y.2‖ ^ 2
  have hq : Continuous (fun y : (ℝ × ℝ) × Signals => supply y.2) := by
    simp only [supply, pair, Complex.normSq_apply]
    fun_prop
  have hR : Continuous R := by
    unfold R rows
    fun_prop
  have pos : ∀ y ∈ Metric.sphere (0 : ℝ × ℝ) 1 ×ˢ Metric.sphere (0 : Signals) 1,
      R y = 0 → 0 < supply y.2 := by
    rintro ⟨p, z⟩ ⟨hp, hz⟩ he
    simp only [mem_sphere_iff_norm, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      pow_eq_zero_iff, norm_eq_zero, R] at hp hz he
    exact positive_supply C D F g v U J O r hc hd hf hg hv hu hj ho hr p z
      (norm_ne_zero_iff.mp (by rw [hp]; norm_num))
      (norm_ne_zero_iff.mp (by rw [hz]; norm_num)) he
  obtain ⟨ε, M, he, hm, h⟩ := penalty hk hn hq hR (fun _ => sq_nonneg _) pos
  exact ⟨ε, M, he, hm, fun p z hp hz => h (p, z) (by simp [hp, hz])⟩


/-- A single pair of constants controls all frequencies, with arbitrary residuals. -/
theorem robust (C D F g v U J O r : ℝ)
    (hc : 0 < C) (hd : 0 < D) (hf : 0 < F) (hg : 0 < g)
    (hv : 0 < v) (hu : 0 < U) (hj : 0 < J) (ho : 0 ≤ O) (hr : 0 ≤ r) :
    ∃ ε M : ℝ, 0 < ε ∧ 0 < M ∧ ∀ (ω : ℝ) (z : Signals),
      ε * ‖z‖ ^ 2 ≤ supply z + M * ‖rows C D F g v U J O r (1, ω) z‖ ^ 2 := by
  obtain ⟨ε, M, he, hm, h⟩ := sphere_bound C D F g v U J O r hc hd hf hg hv hu hj ho hr
  refine ⟨ε, M, he, hm, fun ω z => ?_⟩
  by_cases hz : z = 0
  · rw [hz, norm_zero, zero_pow (by norm_num), mul_zero, show supply 0 = 0 by simp [supply, pair]]
    positivity
  let p : ℝ × ℝ := (1, ω)
  have hp : 1 ≤ ‖p‖ := by simp [p, Prod.norm_def]
  have hp' : 0 < ‖p‖ := by linarith
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let y := ‖z‖⁻¹ • z
  let a := ‖p‖⁻¹ • p
  have ha : ‖a‖ = 1 := by simp [a, norm_smul, inv_mul_cancel₀ hp'.ne']
  have hy : ‖y‖ = 1 := by simp [y, norm_smul, inv_mul_cancel₀ hz'.ne']
  have heq : supply z = ‖z‖ ^ 2 * supply y := by
    rw [← supply_scale, show ‖z‖ • y = z from smul_inv_smul₀ hz'.ne' z]
  have hrq : rows C D F g v U J O r (1, ω) z =
      (‖p‖ * ‖z‖) • rows C D F g v U J O r a y := by
    rw [← rows_scale, show ‖p‖ • a = p from smul_inv_smul₀ hp'.ne' p,
      show ‖z‖ • y = z from smul_inv_smul₀ hz'.ne' z]
  rw [heq, hrq, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h1 := mul_le_mul_of_nonneg_right (h a y ha hy) (sq_nonneg ‖z‖)
  have h2 := mul_nonneg (show 0 ≤ ‖p‖ ^ 2 - 1 by nlinarith)
    (show 0 ≤ M * ‖z‖ ^ 2 * ‖rows C D F g v U J O r a y‖ ^ 2 by positivity)
  linarith only [h1, h2]


/-- Compare the product norm with the sum of squared norms. -/
theorem prod_bounds {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (x : X) (y : Y) :
    ‖x‖ ^ 2 ≤ ‖(x, y)‖ ^ 2 ∧ ‖y‖ ^ 2 ≤ ‖(x, y)‖ ^ 2 ∧
    ‖(x, y)‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [Prod.norm_def]
  rcases le_total ‖x‖ ‖y‖ with h | h
  · rw [max_eq_right h]
    exact ⟨pow_le_pow_left₀ (norm_nonneg _) h _, le_rfl, le_add_of_nonneg_left (sq_nonneg _)⟩
  · rw [max_eq_left h]
    exact ⟨le_rfl, pow_le_pow_left₀ (norm_nonneg _) h _, le_add_of_nonneg_right (sq_nonneg _)⟩

/-- A form of the frequency bound that can be summed over an orthonormal basis. -/
theorem energy_bound (C D F g v U J O r : ℝ)
    (hc : 0 < C) (hd : 0 < D) (hf : 0 < F) (hg : 0 < g)
    (hv : 0 < v) (hu : 0 < U) (hj : 0 < J) (ho : 0 ≤ O) (hr : 0 ≤ r) :
    ∃ ε M : ℝ, 0 < ε ∧ 0 < M ∧ ∀ (ω : ℝ) (x t w c u : ℂ),
      let e := rows C D F g v U J O r (1, ω) (x, t, w, c, u)
      ε * (‖x‖ ^ 2 + ‖t‖ ^ 2 + ‖w‖ ^ 2 + ‖c‖ ^ 2 + ‖u‖ ^ 2) + ‖x‖ ^ 2 / 4 ≤
        pair (x - u) x + M * (‖e.1‖ ^ 2 + ‖e.2.1‖ ^ 2 + ‖e.2.2.1‖ ^ 2 + ‖e.2.2.2‖ ^ 2) := by
  obtain ⟨ε, M, he, hm, h⟩ := robust C D F g v U J O r hc hd hf hg hv hu hj ho hr
  refine ⟨ε / 5, M, by positivity, hm, ?_⟩
  intro ω x t w c u e
  have h₁ : ‖x‖ ^ 2 + ‖t‖ ^ 2 + ‖w‖ ^ 2 + ‖c‖ ^ 2 + ‖u‖ ^ 2 ≤
      5 * ‖(x, t, w, c, u)‖ ^ 2 := by
    linarith only [prod_bounds x (t, w, c, u), prod_bounds t (w, c, u),
      prod_bounds w (c, u), prod_bounds c u]
  have h₂ : ‖e‖ ^ 2 ≤ ‖e.1‖ ^ 2 + ‖e.2.1‖ ^ 2 + ‖e.2.2.1‖ ^ 2 + ‖e.2.2.2‖ ^ 2 := by
    linarith only [prod_bounds e.1 e.2, prod_bounds e.2.1 e.2.2, prod_bounds e.2.2.1 e.2.2.2]
  have hh := h ω (x, t, w, c, u)
  simp only [supply, Complex.normSq_eq_norm_sq] at hh
  linarith only [hh, mul_le_mul_of_nonneg_left h₁ he.le, mul_le_mul_of_nonneg_left h₂ hm.le]

end LeanTheory.CRN.Design.Phase
