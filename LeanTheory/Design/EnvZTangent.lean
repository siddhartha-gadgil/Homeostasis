/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZInvariant

/-! # Uniform control of the differentiated EnvZ rows near frozen rates
Coordinates are derivatives of X, t, p+c, c and V minus the frozen multiple of X.
The transfer rates g and v may vary across the invariant set.
-/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Phase

open scoped Topology InnerProductSpace
open MeasureTheory

/-- Coefficients in order C, D, F, g, v, U, J, O, O/A, B, m.
Here g = b times free OmpR and v = b times free phospho-EnvZ. -/
abbrev Rates := Fin 11 → ℝ

/-- Right sides for the derivatives of t, p+c, c and V, differentiated
once in time. The reference multiple of X in V is ρ. -/
def tangent (ρ : ℝ) (p : Rates) (z : Signals) : ℂ × ℂ × ℂ × ℂ :=
  let (x, t, w, c, u) := z
  let dz := -(x + t + w)
  let dv := u + ρ * x
  let du := dv - p 8 * x
  (p 0 * dz - ((p 1 : ℂ) + p 2 + p 10) * t,
   p 2 * t - p 6 * c - p 10 * w,
   p 3 * (w - c) - p 4 * (du + c) - ((p 5 : ℂ) + p 6 + p 10) * c,
   p 6 * c - p 7 * x + p 8 * p 9 * dz - p 10 * dv)

/-- Sum of five pointwise squared moduli. -/
def signalEnergy (z : Signals) : ℝ :=
  ‖z.1‖ ^ 2 + ‖z.2.1‖ ^ 2 + ‖z.2.2.1‖ ^ 2 + ‖z.2.2.2.1‖ ^ 2 + ‖z.2.2.2.2‖ ^ 2

/-- Sum of the four squared residual moduli. -/
def errorEnergy (y : ℂ × ℂ × ℂ × ℂ) : ℝ :=
  ‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2.1‖ ^ 2 + ‖y.2.2.2‖ ^ 2

/-- The differentiated rows are homogeneous in the signal amplitudes. -/
theorem tangent_smul (ρ : ℝ) (p : Rates) (z : Signals) (a : ℝ) :
    tangent ρ p (a • z) = a • tangent ρ p z := by
  simp only [tangent, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, Complex.real_smul,
    Prod.ext_iff]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Small coefficient errors imply small relative residuals, including at zero input. -/
theorem tangent_near (ρ : ℝ) (p : Rates) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ q in 𝓝 p, ∀ z : Signals,
      errorEnergy (tangent ρ q z - tangent ρ p z) ≤ η * signalEnergy z := by
  let R := fun q z => errorEnergy (tangent ρ q z - tangent ρ p z)
  have h : ∀ᶠ q in 𝓝 p, ∀ z ∈ Metric.sphere (0 : Signals) 1, R q z < η * signalEnergy z := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro z hz
    have hz' : z ≠ 0 := by intro he; simp [he] at hz
    have hs : 0 < signalEnergy z := by
      by_contra! hn
      simp only [signalEnergy] at hn
      apply hz'
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
      have aux (a b c d e : ℝ) (ha : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 ≤ 0) :
          a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
        have hh := sq_nonneg a
        have hi := sq_nonneg b
        have hj := sq_nonneg c
        have hk := sq_nonneg d
        have hl := sq_nonneg e
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
      simpa only [norm_eq_zero] using aux _ _ _ _ _ hn
    have hc : Continuous (fun y : Rates × Signals => R y.1 y.2) := by
      unfold R errorEnergy tangent
      fun_prop
    have hd : Continuous (fun y : Rates × Signals => η * signalEnergy y.2) := by
      unfold signalEnergy
      fun_prop
    apply (isOpen_lt hc hd).mem_nhds
    change R p z < η * signalEnergy z
    simpa [R, errorEnergy] using mul_pos hη hs
  filter_upwards [h] with q hq z
  by_cases hz : z = 0
  · simp [hz, tangent, errorEnergy, signalEnergy]
  let y := ‖z‖⁻¹ • z
  have hy : y ∈ Metric.sphere (0 : Signals) 1 := by
    simp [y, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hh := mul_le_mul_of_nonneg_left (hq y hy).le (sq_nonneg ‖z‖)
  have eq : z = ‖z‖ • y := (smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) z).symm
  rw [eq, tangent_smul ρ q, tangent_smul ρ p, ← smul_sub]
  simp only [errorEnergy, signalEnergy, Prod.smul_fst, Prod.smul_snd, norm_smul,
    Real.norm_eq_abs, abs_norm, mul_pow, R] at hh ⊢
  linarith only [hh]


/-- Residuals in the frozen equations are exactly the differences of the
two differentiated right sides. -/
theorem residual_identity (p : Rates) (r : ℝ) (hρ : p 8 = p 7 * r)
    (hb : p 9 = 0) (hm : p 10 = 0) (x t w c u X T W H V : ℂ) :
    (T, W, H, V + (p 7 : ℂ) * r * X) - tangent (p 8) p (x, t, w, c, u) =
      (T + (((p 0 : ℂ) + p 1 + p 2) * t + p 0 * (x + w)),
       W - (p 2 * t - p 6 * c),
       H + (((p 3 : ℂ) + p 4 + p 5 + p 6) * c - p 3 * w + p 4 * u),
       V + (p 7 : ℂ) * r * X - (p 6 * c - p 7 * x)) := by
  simp only [tangent, hb, hm, hρ, Complex.ofReal_zero, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
  exact ⟨by ring, by ring, by ring, by ring⟩

universe v

/-- A neighborhood of the frozen rates works for every compact invariant flow.
The coefficient vector may vary pointwise, allowing state-dependent transfer speeds.
No small residual assumption is needed beyond the displayed differentiated rows. -/
theorem nearby_estimate (p : Rates) (r : ℝ)
    (hc : 0 < p 0) (hd : 0 < p 1) (hf : 0 < p 2) (hg : 0 < p 3)
    (hv : 0 < p 4) (hu : 0 < p 5) (hj : 0 < p 6) (ho : 0 ≤ p 7) (hr : 0 ≤ r)
    (hρ : p 8 = p 7 * r) (hb : p 9 = 0) (hm : p 10 = 0) :
    ∃ N ∈ 𝓝 p, ∃ B : ℝ, 0 < B ∧
    ∀ {Y : Type v} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      (ν : Measure Y) [IsFiniteMeasure ν] (φ : C(ℝ × Y, Y)),
    (∀ z, φ (0, z) = z) → (∀ t, MeasurePreserving (fun z => φ (t, z)) ν ν) →
    ∀ (f q : Fin 5 → C(Y, ℂ)) (k : Y → Rates) (θ : ℝ),
    (∀ z, k z ∈ N) → (∀ z, k z 8 = p 8 + θ) →
    (∀ i z t, HasDerivAt (fun s => f i (φ (s, z))) (q i (φ (t, z))) t) →
    (∀ z, (q 1 z, q 2 z, q 3 z, q 4 z + (p 8 : ℂ) * q 0 z) =
      tangent (p 8) (k z) (f 0 z, f 1 z, f 2 z, f 3 z, f 4 z)) →
    (∫ z, ‖f 0 z‖ ^ 2 ∂ν) / 8 ≤
      (∫ z, (⟪f 0 z, f 0 z - (f 4 z - (θ : ℂ) • f 0 z)⟫_ℂ).re ∂ν) ∧
    (∫ z, ‖f 0 z‖ ^ 2 ∂ν) + (∫ z, ‖f 1 z‖ ^ 2 ∂ν) + (∫ z, ‖f 2 z‖ ^ 2 ∂ν) +
      (∫ z, ‖f 3 z‖ ^ 2 ∂ν) + (∫ z, ‖f 4 z‖ ^ 2 ∂ν) ≤ B * (∫ z, ‖f 0 z‖ ^ 2 ∂ν) := by
  obtain ⟨η, B, hη, hB, h⟩ := observable_bound.{v} _ _ _ _ _ _ _ _ _
    hc hd hf hg hv hu hj ho hr
  have hh := tangent_near (p 8) p η hη
  have ht : ∀ᶠ k : Rates in 𝓝 p, p 8 - 1 / 8 < k 8 :=
    (isOpen_lt continuous_const (continuous_apply 8)).mem_nhds (by
      change p 8 - 1 / 8 < p 8
      linarith)
  refine ⟨_, hh.and ht, B, hB, ?_⟩
  intro Y _ _ _ _ ν _ φ h₀ hp f q k θ hk hθ hq he
  rcases isEmpty_or_nonempty Y with hy | hn
  · simp [ν.eq_zero_of_isEmpty]
  obtain ⟨y⟩ := hn
  have hθ' : -(1 / 8) ≤ θ := by
    have hy : p 8 - 1 / 8 < k y 8 := (hk y).2
    linarith [hθ y]
  apply h ν φ h₀ hp f q θ hθ' hq
  intro z
  have hs := (hk z).1 (f 0 z, f 1 z, f 2 z, f 3 z, f 4 z)
  rw [← he z, show (p 8 : ℂ) * q 0 z = (p 7 : ℂ) * r * q 0 z by
    rw [hρ, Complex.ofReal_mul], residual_identity p r hρ hb hm] at hs
  exact hs

end LeanTheory.CRN.Design.Phase
