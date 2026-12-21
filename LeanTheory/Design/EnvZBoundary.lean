/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZEnergy
public import LeanTheory.Design.EnvZOccupation

/-! # Boundary terms in the nonlinear EnvZ balances -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Phase
open MeasureTheory Set

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (γ : C(ℝ, X)) (l h : ℝ)

local notation "ν" => occupation γ l h

/-- Storage dissipation on one interval, including the storage increment. -/
theorem weighted_window (hlh : l ≤ h)
    (A k O : ℝ) (hA : 0 < A) (hk : 0 < k)
    (a j da dj x u b w L : X → ℝ)
    (ha : Continuous a) (hj : Continuous j) (hda : Continuous da) (hdj : Continuous dj)
    (hx : Continuous x) (hu : Continuous u) (hb : Continuous b) (hw : Continuous w)
    (han : ∀ z, 0 < a z) (hjn : ∀ z, 0 < j z) (hl : ∀ z, 0 ≤ L z)
    (he : ∀ z, da z = j z - L z * a z)
    (h₁ : ∀ t ∈ Ioo l h, HasDerivAt (fun s => a (γ s)) (da (γ t)) t)
    (h₂ : ∀ t ∈ Ioo l h, HasDerivAt (fun s => da (γ s))
      ((fun y => dj y - L y * da y - k * a y * (da y - (x y - u y))) (γ t)) t)
    (h₃ : ∀ t ∈ Ioo l h, HasDerivAt (fun s => x (γ s)) (b (γ t) - A * da (γ t)) t)
    (h₄ : ∀ t ∈ Ioo l h, HasDerivAt (fun s => u (γ s)) (w (γ t) + O * da (γ t)) t) :
    (∫ z, dissipationCost A k (a z) (j z) (da z) ∂ν) +
      (storage A k (a (γ h)) (da (γ h)) (x (γ h)) (u (γ h)) -
        storage A k (a (γ l)) (da (γ l)) (x (γ l)) (u (γ l))) ≤
      ∫ z, forcing A k O (j z) (dj z) (x z) (u z) (b z) (w z) ∂ν := by
  let P := fun z => power A k O (a z) (j z) (da z) (dj z) (x z) (u z) (b z) (w z)
  have hn : ∀ z, a z ≠ 0 := fun z => (han z).ne'
  have hc : Continuous P := by unfold P power; fun_prop
  have hP := occupation_derivative γ l h hlh
    (fun z => storage A k (a z) (da z) (x z) (u z)) P
    (by unfold storage; fun_prop) hc (fun t ht =>
      storage_derivative A k O hk _ _ _ _ t _ _ _ _ _ (han _) (he _)
        (h₁ t ht) (h₂ t ht) (h₃ t ht) (h₄ t ht))
  have hi (f : X → ℝ) (hf : Continuous f) : Integrable f ν :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcost := hi (fun z => dissipationCost A k (a z) (j z) (da z))
    (by unfold dissipationCost; fun_prop)
  have hforce := hi (fun z => forcing A k O (j z) (dj z) (x z) (u z) (b z) (w z))
    (by unfold forcing; fun_prop (disch := exact fun z => mul_ne_zero hk.ne' (hjn z).ne'))
  have hh := integral_mono (hcost.add (hi P hc)) hforce
    (fun z => absorb A k O _ _ _ _ _ _ _ _ hA hk (hjn z)
      ((he z).le.trans (sub_le_self _ (mul_nonneg (hl z) (han z).le))))
  simpa only [Pi.add_apply, integral_add hcost (hi P hc), hP] using hh

/-- Weighted inequality for the eight-species mass-action model on a finite
time interval. The source j and loss rate L need only have the indicated signs. -/
theorem weighted_flow_window (hlh : l ≤ h)
    (k : Fin 11 → ℝ) (m E R : ℝ) (y : C(X, Fin 8 → ℝ))
    (hA : 0 < k 0) (hk : 0 < k 8) (han : ∀ z, 0 < y z 0)
    (hdy : ∀ t ∈ Ioo l h, ∀ i, HasDerivAt (fun s => y (γ s) i) (velocity k m E R (y (γ t)) i) t) :
    let v := fun z => velocity k m E R (y z)
    let x := fun z => v z 0 + v z 7
    let u := fun z => v z 6 + v z 7
    let j := fun z => k 1 * y z 1 + (k 9 + k 10) * (y z 0 + y z 7)
    let L := fun z => k 0 + m + (k 9 + k 10) + k 8 * y z 6
    let dj := fun z => k 1 * v z 1 + (k 9 + k 10) * x z
    let b := fun z => k 1 * v z 1 - m * x z
    let w := fun z => k 7 * v z 5 - k 10 * x z - m * u z
    (∀ z, 0 < j z) → (∀ z, 0 ≤ L z) →
    (∫ z, dissipationCost (k 0) (k 8) (y z 0) (j z) (v z 0) ∂ν) +
      (storage (k 0) (k 8) (y (γ h) 0) (v (γ h) 0) (x (γ h)) (u (γ h)) -
        storage (k 0) (k 8) (y (γ l) 0) (v (γ l) 0) (x (γ l)) (u (γ l))) ≤
      ∫ z, forcing (k 0) (k 8) (k 10) (j z) (dj z) (x z) (u z) (b z) (w z) ∂ν := by
  intro v x u j L dj b w hj hl
  have hv (i : Fin 8) : Continuous (fun z => v z i) := by
    fin_cases i <;> simp only [v, velocity, envz_field, Fin.isValue] <;> fun_prop
  have he (z : X) : v z 0 = j z - L z * y z 0 := by
    simp [v, velocity, envz_field, j, L]
    ring
  have hs (t : ℝ) (ht : t ∈ Ioo l h) (i : Fin 5) :
      HasDerivAt (fun s => group 0 (v (γ s)) i)
        (slopes k m 0 (y (γ t)) (v (γ t)) i) t := by
    simp only [v, grouped_velocity]
    exact signal_derivatives k m 0 (fun s => y (γ s)) _ t (hdy t ht) i
  apply weighted_window γ l h hlh (k 0) (k 8) (k 10) hA hk (fun z => y z 0) j
    (fun z => v z 0) dj x u b w L (by fun_prop) (by unfold j; fun_prop)
    (hv 0) (by unfold dj x; fun_prop) ((hv 0).add (hv 7)) ((hv 6).add (hv 7))
    (by unfold b x; fun_prop) (by unfold w x u; fun_prop) han hj hl he
    (fun t ht => hdy t ht 0)
  · intro t ht
    have h₁ := ((hdy t ht 1).const_mul (k 1)).add
      (((hdy t ht 0).add (hdy t ht 7)).const_mul (k 9 + k 10))
    have h₂ := (hasDerivAt_const t (k 0 + m + (k 9 + k 10))).add
      ((hdy t ht 6).const_mul (k 8))
    convert (h₁.sub (h₂.mul (hdy t ht 0))) using 1
    · funext s
      exact he _
    · change dj _ - L _ * v _ 0 - _ = _
      simp only [Pi.add_apply, dj, x, u, L, v]
      ring
  · intro t ht
    convert hs t ht 0 using 1
    · rfl
    · simp [b, x, slopes]
      ring
  · intro t ht
    convert hs t ht 4 using 1
    · funext s
      simp [group, u]
    · simp [w, x, u, slopes]
      ring

/-- Logarithmic balance with its primitive evaluated at both endpoints. -/
theorem log_balance_window (hlh : l ≤ h)
    (A k C : ℝ) (hk : k ≠ 0) (a d j da dd dj b : X → ℝ)
    (ha : Continuous a) (hd : Continuous d) (hj : Continuous j)
    (hda : Continuous da) (hdd : Continuous dd) (hdj : Continuous dj) (hb : Continuous b)
    (hn : ∀ z, a z ≠ 0) (he : ∀ z, da z = j z - C * a z - k * a z * (a z - d z))
    (ha' : ∀ t ∈ Ioo l h, HasDerivAt (fun s => a (γ s)) (da (γ t)) t)
    (hd' : ∀ t ∈ Ioo l h, HasDerivAt (fun s => d (γ s)) (dd (γ t)) t)
    (hj' : ∀ t ∈ Ioo l h, HasDerivAt (fun s => j (γ s)) (dj (γ t)) t) :
    (∫ z, (b z - A * a z) * dd z ∂ν) +
      (primitive A k C (a (γ h)) (d (γ h)) (j (γ h)) -
        primitive A k C (a (γ l)) (d (γ l)) (j (γ l))) =
      ∫ z, b z * dd z + dj z * (A / k * Real.log (a z)) + A * da z ^ 2 / (k * a z) ∂ν := by
  let G := fun z => A * a z * dd z + dj z * (A / k * Real.log (a z)) +
    A * da z ^ 2 / (k * a z)
  have hg : Continuous G := by
    unfold G
    fun_prop (disch := exact fun z => mul_ne_zero hk (hn z))
  have hh := occupation_derivative γ l h hlh (fun z => primitive A k C (a z) (d z) (j z)) G
    (by unfold primitive; fun_prop (disch := exact hn _)) hg
    (fun t ht => primitive_derivative A k C hk _ _ _ t _ _ _ (ha' t ht) (hd' t ht)
      (hj' t ht) (hn _) (he _))
  have hi : Integrable (fun z => (b z - A * a z) * dd z) ν :=
    (show Continuous (fun z => (b z - A * a z) * dd z) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← hh,
    ← integral_add hi (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  apply integral_congr_ae
  filter_upwards with z
  unfold G
  ring

/-- Equation (5) for the eight-species velocity. Only nonvanishing ADP-bound
EnvZ and nonzero removal association are needed beyond the measured dynamics. -/
theorem removal_identity_window (hlh : l ≤ h)
    (k : Fin 11 → ℝ) (m E R : ℝ) (y : C(X, Fin 8 → ℝ))
    (hk : k 8 ≠ 0) (hn : ∀ z, y z 0 ≠ 0)
    (hdy : ∀ t ∈ Ioo l h, ∀ i, HasDerivAt (fun s => y (γ s) i) (velocity k m E R (y (γ t)) i) t) :
    let v := fun z => velocity k m E R (y z)
    let x := fun z => v z 0 + v z 7
    let b := fun z => k 1 * y z 1 - m * (y z 0 + y z 7)
    let dj := fun z => k 1 * v z 1 + (k 9 + k 10) * x z
    (∫ z, x z * (v z 0 - v z 6) ∂ν) +
      (primitive (k 0) (k 8) (k 0 + m + (k 9 + k 10)) (y (γ h) 0) (y (γ h) 0 - y (γ h) 6)
          (k 1 * y (γ h) 1 + (k 9 + k 10) * (y (γ h) 0 + y (γ h) 7)) -
        primitive (k 0) (k 8) (k 0 + m + (k 9 + k 10)) (y (γ l) 0) (y (γ l) 0 - y (γ l) 6)
          (k 1 * y (γ l) 1 + (k 9 + k 10) * (y (γ l) 0 + y (γ l) 7))) =
      ∫ z, b z * (v z 0 - v z 6) + dj z * (k 0 / k 8 * Real.log (y z 0)) +
        k 0 * (v z 0) ^ 2 / (k 8 * y z 0) ∂ν := by
  intro v x b dj
  let j := fun z => k 1 * y z 1 + (k 9 + k 10) * (y z 0 + y z 7)
  have hv (i : Fin 8) : Continuous (fun z => v z i) := by
    fin_cases i <;> simp only [v, velocity, envz_field, Fin.isValue] <;> fun_prop
  have hh := log_balance_window γ l h hlh (k 0) (k 8) (k 0 + m + (k 9 + k 10)) hk
    (fun z => y z 0) (fun z => y z 0 - y z 6) j (fun z => v z 0) (fun z => v z 0 - v z 6)
    dj b (by fun_prop) (by fun_prop) (by unfold j; fun_prop) (hv 0) ((hv 0).sub (hv 6))
    (by unfold dj x; fun_prop) (by unfold b; fun_prop) hn
    (by intro z; simp [v, velocity, envz_field, j]; ring)
    (fun t ht => hdy t ht 0) (fun t ht => (hdy t ht 0).sub (hdy t ht 6))
    (fun t ht => ((hdy t ht 1).const_mul (k 1)).add
      (((hdy t ht 0).add (hdy t ht 7)).const_mul (k 9 + k 10)))
  refine Eq.trans (congrArg (· + _) ?_) hh
  apply integral_congr_ae
  filter_upwards with z
  apply congrArg (· * (v z 0 - v z 6))
  simp [x, b, v, velocity, envz_field]
  ring

end LeanTheory.CRN.Design.Phase
