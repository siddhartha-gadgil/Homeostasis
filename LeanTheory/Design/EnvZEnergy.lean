/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZLog

/-! # Weighted derivative estimate for EnvZ
A single differentiated observable retains the positive logarithmic term.
In this file x and u stand for the derivatives of X and the physical pool u.
-/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Phase
open MeasureTheory

/-- Primitive combining the derivative of a and the X balance. -/
def storage (A k a da x u : ℝ) : ℝ :=
  A / (2 * k) * (da ^ 2 / a) + x ^ 2 / 2 - x * u

/-- Derivative of the storage after eliminating the second derivatives.
Here b is the derivative of Bz−mX, and w = Jc'−Ox−mu. -/
def power (A k O a j da dj x u b w : ℝ) : ℝ :=
  b * (x - u) - x * w - O * x * da - A * da ^ 2 +
    A / k * (dj * (da / a) - (j - da / 2) * (da / a) ^ 2)

/-- Exact differentiated observable using the three reaction balances. -/
theorem storage_derivative (A k O : ℝ) (hk : 0 < k)
    (a da x u : ℝ → ℝ) (t j dj b w L : ℝ) (ha : 0 < a t)
    (he : da t = j - L * a t)
    (h₁ : HasDerivAt a (da t) t)
    (h₂ : HasDerivAt da (dj - L * da t - k * a t * (da t - (x t - u t))) t)
    (h₃ : HasDerivAt x (b - A * da t) t)
    (h₄ : HasDerivAt u (w + O * da t) t) :
    HasDerivAt (fun s => storage A k (a s) (da s) (x s) (u s))
      (power A k O (a t) j (da t) dj (x t) (u t) b w) t := by
  have h := (((((h₂.pow 2).div h₁ ha.ne').const_mul (A / (2 * k))).add
    ((h₃.pow 2).div_const 2)).sub (h₃.mul h₄))
  convert h using 1
  · rfl
  unfold power
  rw [Pi.pow_apply]
  rw [show j = da t + L * a t by linarith]
  field_simp
  ring

/-- Coercive terms controlling both the ordinary and logarithmic derivatives. -/
def dissipationCost (A k a j da : ℝ) : ℝ :=
  A / 2 * da ^ 2 + A * j / (4 * k) * (da / a) ^ 2

/-- Terms involving only the controlled grouped derivatives. -/
def forcing (A k O j dj x u b w : ℝ) : ℝ :=
  b * (x - u) - x * w + O ^ 2 / (2 * A) * x ^ 2 + A / (k * j) * dj ^ 2

/-- Absorb the mixed terms simultaneously, without a bound on 1/(ka). -/
theorem absorb (A k O a j da dj x u b w : ℝ) (hA : 0 < A) (hk : 0 < k)
    (hj : 0 < j) (hd : da ≤ j) :
    dissipationCost A k a j da + power A k O a j da dj x u b w ≤
      forcing A k O j dj x u b w := by
  rw [← sub_nonneg]
  have eq : forcing A k O j dj x u b w -
      (dissipationCost A k a j da + power A k O a j da dj x u b w) =
      (A * da + O * x) ^ 2 / (2 * A) +
      A / k * ((2 * dj - j * (da / a)) ^ 2 / (4 * j) +
        (j - da) / 2 * (da / a) ^ 2) := by
    unfold forcing dissipationCost power
    generalize da / a = l
    field_simp
    ring
  rw [eq]
  have h := sub_nonneg.mpr hd
  positivity


variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (ν : Measure X) [IsFiniteMeasure ν] (φ : C(ℝ × X, X))

/-- Integrated weighted derivative inequality under the grouped reaction balances. -/
theorem weighted (h₀ : ∀ z, φ (0, z) = z)
    (hp : ∀ t, MeasurePreserving (fun z => φ (t, z)) ν ν)
    (A k O : ℝ) (hA : 0 < A) (hk : 0 < k)
    (a j da dj x u b w L : X → ℝ)
    (ha : Continuous a) (hj : Continuous j) (hda : Continuous da) (hdj : Continuous dj)
    (hx : Continuous x) (hu : Continuous u) (hb : Continuous b) (hw : Continuous w)
    (han : ∀ z, 0 < a z) (hjn : ∀ z, 0 < j z) (hl : ∀ z, 0 ≤ L z)
    (he : ∀ z, da z = j z - L z * a z)
    (h₁ : ∀ z t, HasDerivAt (fun s => a (φ (s, z))) (da (φ (t, z))) t)
    (h₂ : ∀ z t, HasDerivAt (fun s => da (φ (s, z)))
      ((fun y => dj y - L y * da y - k * a y * (da y - (x y - u y))) (φ (t, z))) t)
    (h₃ : ∀ z t, HasDerivAt (fun s => x (φ (s, z))) (b (φ (t, z)) - A * da (φ (t, z))) t)
    (h₄ : ∀ z t, HasDerivAt (fun s => u (φ (s, z))) (w (φ (t, z)) + O * da (φ (t, z))) t) :
    (∫ z, dissipationCost A k (a z) (j z) (da z) ∂ν) ≤
      ∫ z, forcing A k O (j z) (dj z) (x z) (u z) (b z) (w z) ∂ν := by
  let P := fun z => power A k O (a z) (j z) (da z) (dj z) (x z) (u z) (b z) (w z)
  have hn : ∀ z, a z ≠ 0 := fun z => (han z).ne'
  have hc : Continuous P := by unfold P power; fun_prop
  have h := mean_derivative ν φ h₀ hp
    (fun z => storage A k (a z) (da z) (x z) (u z)) P
    (by unfold storage; fun_prop) hc (fun z t =>
      storage_derivative A k O hk _ _ _ _ t _ _ _ _ _ (han _) (he _)
        (h₁ z t) (h₂ z t) (h₃ z t) (h₄ z t))
  have hi (f : X → ℝ) (hf : Continuous f) : Integrable f ν :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcost := hi (fun z => dissipationCost A k (a z) (j z) (da z))
    (by unfold dissipationCost; fun_prop)
  have hforce := hi (fun z => forcing A k O (j z) (dj z) (x z) (u z) (b z) (w z))
    (by unfold forcing; fun_prop (disch := exact fun z => mul_ne_zero hk.ne' (hjn z).ne'))
  have hh := integral_mono (hcost.add (hi P hc)) hforce
    (fun z => absorb A k O _ _ _ _ _ _ _ _ hA hk (hjn z)
      ((he z).le.trans (sub_le_self _ (mul_nonneg (hl z) (han z).le))))
  simpa only [Pi.add_apply, integral_add hcost (hi P hc), h, add_zero] using hh

/-- Weighted inequality for the eight-species mass-action model on a compact
invariant space. The source j and loss rate L need only have the indicated signs. -/
theorem weighted_flow (h₀ : ∀ z, φ (0, z) = z)
    (hp : ∀ t, MeasurePreserving (fun z => φ (t, z)) ν ν)
    (k : Fin 11 → ℝ) (m E R : ℝ) (y : C(X, Fin 8 → ℝ))
    (hA : 0 < k 0) (hk : 0 < k 8) (han : ∀ z, 0 < y z 0)
    (hdy : ∀ z t i, HasDerivAt (fun s => y (φ (s, z)) i) (velocity k m E R (y (φ (t, z))) i) t) :
    let v := fun z => velocity k m E R (y z)
    let x := fun z => v z 0 + v z 7
    let u := fun z => v z 6 + v z 7
    let j := fun z => k 1 * y z 1 + (k 9 + k 10) * (y z 0 + y z 7)
    let L := fun z => k 0 + m + (k 9 + k 10) + k 8 * y z 6
    let dj := fun z => k 1 * v z 1 + (k 9 + k 10) * x z
    let b := fun z => k 1 * v z 1 - m * x z
    let w := fun z => k 7 * v z 5 - k 10 * x z - m * u z
    (∀ z, 0 < j z) → (∀ z, 0 ≤ L z) →
    (∫ z, dissipationCost (k 0) (k 8) (y z 0) (j z) (v z 0) ∂ν) ≤
      ∫ z, forcing (k 0) (k 8) (k 10) (j z) (dj z) (x z) (u z) (b z) (w z) ∂ν := by
  intro v x u j L dj b w hj hl
  have hv (i : Fin 8) : Continuous (fun z => v z i) := by
    fin_cases i <;> simp only [v, velocity, envz_field, Fin.isValue] <;> fun_prop
  have he (z : X) : v z 0 = j z - L z * y z 0 := by
    simp [v, velocity, envz_field, j, L]
    ring
  have hs (z : X) (t : ℝ) (i : Fin 5) :
      HasDerivAt (fun s => group 0 (v (φ (s, z))) i)
        (slopes k m 0 (y (φ (t, z))) (v (φ (t, z))) i) t := by
    simp only [v, grouped_velocity]
    exact signal_derivatives k m 0 (fun s => y (φ (s, z))) _ t (hdy z t) i
  apply weighted ν φ h₀ hp (k 0) (k 8) (k 10) hA hk (fun z => y z 0) j
    (fun z => v z 0) dj x u b w L (by fun_prop) (by unfold j; fun_prop)
    (hv 0) (by unfold dj x; fun_prop) ((hv 0).add (hv 7)) ((hv 6).add (hv 7))
    (by unfold b x; fun_prop) (by unfold w x u; fun_prop) han hj hl he
    (fun z t => hdy z t 0)
  · intro z t
    have h₁ := ((hdy z t 1).const_mul (k 1)).add
      (((hdy z t 0).add (hdy z t 7)).const_mul (k 9 + k 10))
    have h₂ := (hasDerivAt_const t (k 0 + m + (k 9 + k 10))).add
      ((hdy z t 6).const_mul (k 8))
    convert (h₁.sub (h₂.mul (hdy z t 0))) using 1
    · funext s
      exact he _
    · change dj _ - L _ * v _ 0 - _ = _
      simp only [Pi.add_apply, dj, x, u, L, v]
      ring
  · intro z t
    convert hs z t 0 using 1
    · rfl
    · simp [b, x, slopes]
      ring
  · intro z t
    convert hs z t 4 using 1
    · funext s
      simp [group, u]
    · simp [w, x, u, slopes]
      ring

end LeanTheory.CRN.Design.Phase
