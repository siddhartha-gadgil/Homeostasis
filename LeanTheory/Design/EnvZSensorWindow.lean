/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZSensorAverage
public import LeanTheory.Design.EnvZSensorInputs
public import LeanTheory.Design.EnvZOccupation

/-! # The two-input sensor bound along finite trajectories -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

open MeasureTheory SkewCompression
open scoped InnerProductSpace

variable {Y : Type*} [TopologicalSpace Y]
  {k : Chain} {m : ℝ} {w : Fin 6 → ℝ}

/-- Complex version of the time rows, tested by any functional on observables. -/
theorem test_rows (x d : Fin 6 → C(Y, ℂ)) (a b : C(Y, ℂ))
    (h : ∀ y, mass (fun i => x i y) = 0 ∧
      balance k m (fun i => x i y) - forcing k w (a y) (b y) + (fun i => d i y) = 0)
    (L : C(Y, ℂ) →ₗ[ℂ] ℂ) :
    mass (fun i => L (x i)) = 0 ∧
    balance k m (fun i => L (x i)) - forcing k w (L a) (L b) + (fun i => L (d i)) = 0 := by
  constructor
  · have he : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 = 0 := by
      ext1 y
      exact (h y).1
    simpa only [mass,map_add,map_zero] using congrArg L he
  · funext i
    fin_cases i <;> simp only [balance,forcing,LinearMap.coe_mk,AddHom.coe_mk,Pi.sub_apply,
      Pi.add_apply,Pi.zero_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
      Fin.isValue,Fin.reduceFinMk]
    all_goals
      simp only [← smul_eq_mul,← map_smul,← map_add,← map_sub,← map_neg,← map_zero L]
      apply congrArg L
      ext1 y
    · exact congrFun (h y).2 0
    · exact congrFun (h y).2 1
    · exact congrFun (h y).2 2
    · exact congrFun (h y).2 3
    · exact congrFun (h y).2 4
    · exact congrFun (h y).2 5

/-- Map real time balances into the complex residual equations. -/
theorem TimeRows.complex {x d : Fin 6 → ℝ} {a b : ℝ} (h : TimeRows k m w x d a b) :
    mass (fun i => x i) = 0 ∧
    balance k m (fun i => x i) - forcing k w a b + (fun i => (d i : ℂ)) = 0 := by
  constructor
  · simp only [mass]
    exact_mod_cast h.total
  · funext i
    fin_cases i <;> simp only [balance,forcing,LinearMap.coe_mk,AddHom.coe_mk,Pi.sub_apply,
      Pi.add_apply,Pi.zero_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
      Fin.isValue,Fin.reduceFinMk] <;> norm_cast
    all_goals linarith only [h.free,h.adp,h.removal,h.atp,h.phospho,h.transfer]

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The norm of an observable on a time window, with no division by duration. -/
def windowNorm (γ : C(ℝ, Y)) (l h : ℝ) (f : C(Y, ℂ)) : ℝ :=
  ‖ContinuousMap.toLp 2 (Phase.occupation γ l h) ℂ f‖

/-- Integrated gain with a duration-independent additive cost. The same
constant works for every path in the specified compact observation space. -/
theorem window_gain (hm : 0 ≤ m) (hw : Weights k m w) {c : ℝ} (hc : 1.011 < c)
    (j : Fin 6) (x d : Fin 6 → C(Y, ℂ)) (a b : C(Y, ℂ))
    (he : ∀ y, mass (fun i => x i y) = 0 ∧
      balance k m (fun i => x i y) - forcing k w (a y) (b y) + (fun i => d i y) = 0) :
    ∃ C : C(Y × Y, ℝ), (∀ z, (∀ i, x i z = 0) → (∀ i, d i z = 0) →
      a z = 0 → b z = 0 → C (z,z) = 0) ∧ ∀ (γ : C(ℝ, Y)) (l h : ℝ), l ≤ h →
      (∀ i t, t ∈ Set.Ioo l h → HasDerivAt (fun s => x i (γ s)) (d i (γ t)) t) →
      windowNorm γ l h (x j) ≤
        c * w j * (windowNorm γ l h a + windowNorm γ l h b) + C (γ l, γ h) := by
  obtain ⟨M,hM,H⟩ := gram_gain hm hw hc j
  let q := fun (f : C(Y, ℂ)) (z : Y × Y) => ‖f z.1‖ + ‖f z.2‖
  let P := fun z => c * w j * (2 * q a z + 2 * q b z) +
    M * ∑ i, 2 * (q (x i) z + q (d i) z)
  refine ⟨⟨P,by unfold P q; fun_prop⟩,?_,?_⟩
  · intro z hx hd ha hb
    simp [P,q,hx,hd,ha,hb]
  intro γ l h hlh hd
  let r₀ := fun f => q f (γ l, γ h)
  have he₁ (f : C(Y, ℂ)) : ‖f (γ l)‖ ≤ r₀ f := le_add_of_nonneg_right (norm_nonneg _)
  have he₂ (f : C(Y, ℂ)) : ‖f (γ h)‖ ≤ r₀ f := le_add_of_nonneg_left (norm_nonneg _)
  have hp (f : C(Y, ℂ)) : 0 ≤ r₀ f := (norm_nonneg _).trans (he₁ f)
  let R := fun i => 2 * (r₀ (x i) + r₀ (d i))
  let ν := Phase.occupation γ l h
  let A := ContinuousMap.toLp 2 ν ℂ (E := ℂ)
  let F : C(Y, ℂ) →ₗ[ℂ] Extended (Lp ℂ 2 ν) :=
    { toFun := fun f => attach (A f) (f (γ l)) (f (γ h))
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul,RingHom.id_apply]; rfl }
  let D := fun i => attach (A (d i)) (x i (γ l) / 2) (-x i (γ h) / 2)
  let r := fun i => D i - F (d i)
  have ht : Tested k m w (fun i => F (x i)) D (F a) (F b) r := by
    intro L
    obtain ⟨h₀,h₁⟩ := test_rows x d a b he (L.comp F)
    refine ⟨h₀,?_⟩
    funext i
    have hh := congrFun h₁ i
    simp only [Pi.add_apply,Pi.zero_apply,LinearMap.comp_apply] at hh
    simp only [r,map_sub,Pi.add_apply]
    linear_combination hh
  have hg := H (fun i => F (x i)) D (F a) (F b) r
    (corrected _ _ _ _ (Phase.occupation_gram γ l h hlh x d hd)) ht
  have hnorm (f : C(Y, ℂ)) :
      ‖A f‖ ≤ ‖F f‖ ∧ ‖F f‖ ≤ ‖A f‖ + 2 * r₀ f := by
    have hh : ‖F f‖ ^ 2 = ‖A f‖ ^ 2 + (‖f (γ l)‖ ^ 2 + ‖f (γ h)‖ ^ 2) := attach_sq _ _ _
    constructor
    · exact le_of_sq_le_sq (by rw [hh]; exact le_add_of_nonneg_right (by positivity))
        (norm_nonneg _)
    · apply le_of_sq_le_sq _ (by positivity)
      rw [hh]
      nlinarith [he₁ f,he₂ f,
        norm_nonneg (f (γ l)),norm_nonneg (f (γ h)),norm_nonneg (A f),hp f]
  have hr (i : Fin 6) : ‖r i‖ ≤ R i := by
    have eq : r i = attach (0 : Lp ℂ 2 ν) (x i (γ l) / 2 - d i (γ l))
        (-x i (γ h) / 2 - d i (γ h)) := by
      change attach (A (d i) - A (d i)) _ _ = _
      rw [sub_self]; rfl
    have h₁ := norm_sub_le (x i (γ l) / 2) (d i (γ l))
    have h₂ := norm_sub_le (-x i (γ h) / 2) (d i (γ h))
    rw [norm_div,Complex.norm_ofNat] at h₁
    rw [norm_div,Complex.norm_ofNat,norm_neg] at h₂
    have hs (u v : ℂ) (y : Y) (hu : ‖u‖ ≤ ‖x i y‖ / 2 + ‖v‖) (hv : v = d i y)
        (hy : ∀ f : C(Y, ℂ), ‖f y‖ ≤ r₀ f) :
        ‖u‖ ^ 2 ≤ (r₀ (x i) + r₀ (d i)) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [hv] at hu
      linarith [hy (x i),hy (d i),hp (x i)]
    have := hp (x i)
    have := hp (d i)
    unfold R
    apply le_of_sq_le_sq _ (by positivity)
    rw [eq,attach_sq,norm_zero]
    linarith only [hs _ _ _ h₁ rfl he₁,hs _ _ _ h₂ rfl he₂,sq_nonneg (r₀ (x i) + r₀ (d i))]
  refine (hnorm _).1.trans (hg.trans ?_)
  change _ ≤ c * w j * (‖A a‖ + ‖A b‖) + _
  change _ ≤ _ + (c * w j * (2 * r₀ a + 2 * r₀ b) + M * ∑ i, R i)
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (hnorm a).2 (hnorm b).2)
    (mul_nonneg (show 0 ≤ c by linarith) (hw.pos j).le),
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hr i)) hM.le]

/-- Unnormalized square-integral norm on an observation window. -/
def energy (l h : ℝ) (f : ℝ → ℝ) : ℝ := Real.sqrt (∫ t in l..h, f t ^ 2)

/-- Evaluate the Hilbert norm on the real signal along the path. -/
theorem eval_norm (γ : C(ℝ, Y)) (l h : ℝ) (hlh : l ≤ h) (f : Y → ℝ)
    (hf : Continuous f) :
    windowNorm γ l h ⟨fun z => (f z : ℂ),by fun_prop⟩ = energy l h (fun t => f (γ t)) := by
  let F : C(Y, ℂ) := ⟨fun z => (f z : ℂ),by fun_prop⟩
  have he := Phase.square_integral (Phase.occupation γ l h) F
  rw [Phase.occupation_integral γ l h hlh _ (by fun_prop)] at he
  simp only [F,ContinuousMap.coe_mk,Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
  unfold energy
  rw [he,Real.sqrt_sq (norm_nonneg _)]
  rfl

/-- The sensor deviations of the physical eight-species system obey the
two-input gain estimate up to a fixed cost independent of window duration.
The reference state can have zero or positive dilution. -/
theorem physical_gain (k : Fin 11 → ℝ) (m E R : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E) (hx : Growth.PositiveSteady k m E R x)
    (y : C(Y, Fin 8 → ℝ)) (ht : ∀ z, envzCons (y z) = envzCons x)
    {c : ℝ} (hc : 1.011 < c) (j : Fin 6) :
    ∃ B : C(Y × Y, ℝ), (∀ z, y z = x → B (z,z) = 0) ∧ ∀ (γ : C(ℝ, Y)) (l h : ℝ), l ≤ h →
      (∀ t ∈ Set.Ioo l h, ∀ i, HasDerivAt (fun s => y (γ s) i)
        (Phase.velocity k m E R (y (γ t)) i) t) →
      energy l h (fun t => y (γ t) (index j) - x (index j)) ≤
        c * x (index j) * (energy l h (fun t => inputH k m x (y (γ t))) +
          energy l h (fun t => inputP x (y (γ t)))) + B (γ l, γ h) := by
  let f : Fin 6 → C(Y, ℂ) := fun i =>
    ⟨fun z => ↑(y z (index i) - x (index i)),by fun_prop⟩
  have cv (i : Fin 8) : Continuous (fun z => Phase.velocity k m E R (y z) i) := by
    fin_cases i <;> simp only [Phase.velocity,envz_field,Fin.isValue] <;> fun_prop
  let d : Fin 6 → C(Y, ℂ) := fun i =>
    ⟨fun z => ↑(Phase.velocity k m E R (y z) (index i)), Complex.continuous_ofReal.comp (cv _)⟩
  have ca : Continuous (fun z => inputH k m x (y z)) := by unfold inputH; fun_prop
  have cb : Continuous (fun z => inputP x (y z)) := by unfold inputP; fun_prop
  let a : C(Y, ℂ) := ⟨fun z => ↑(inputH k m x (y z)),Complex.continuous_ofReal.comp ca⟩
  let b : C(Y, ℂ) := ⟨fun z => ↑(inputP x (y z)),Complex.continuous_ofReal.comp cb⟩
  obtain ⟨B,hB,H⟩ := window_gain hm (frozen_weights k m E R x hk hm he hx) hc j f d a b
    (fun z => (physical_rows k m E R x (y z) hk hx (ht z)).complex)
  refine ⟨B,?_,?_⟩
  · intro z hz
    apply hB
    · simp [f,hz]
    · intro i
      have eq : Phase.velocity k m E R x (index i) = 0 := hx.2 _
      simp [d,hz,eq]
    · simp [a,inputH,hz]
    · simp [b,inputP,hz]
  intro γ l h hlh hd
  have h₁ := H γ l h hlh fun i t ht' =>
    ((hd t ht' (index i)).sub_const (x (index i))).ofReal_comp
  rw [← eval_norm γ l h hlh (fun z => y z (index j) - x (index j)) (by fun_prop),
    ← eval_norm γ l h hlh _ ca,← eval_norm γ l h hlh _ cb]
  exact h₁

end LeanTheory.CRN.Design.Sensor
