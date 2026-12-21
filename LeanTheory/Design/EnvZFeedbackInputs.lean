/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZFeedback
public import LeanTheory.Design.EnvZPoolCluster

/-! # Substrate feedback in the physical coordinates -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

/-- Occupancy-corrected upper bound for the transfer share. -/
def share (ρ t : ℝ) := ρ * (1 - (1 - ρ) * t)

/-- The transfer contribution decreases when the removal complex
occupies a larger fraction of the sensor. -/
theorem share_le (m u v ρ t : ℝ) (hm : 0 ≤ m) (hu : 0 < u) (hv : 0 ≤ v)
    (hr : 0 ≤ ρ) (hr' : ρ < 1) (_ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : v * (1 - ρ) ≤ m * ((1 - t) * ρ)) :
    v / (m + u + v) ≤ share ρ t := by
  have ha : 0 < 1 - ρ*t := by
    linarith [mul_le_mul_of_nonneg_left ht' hr]
  have hb : 0 ≤ (1 - t)*ρ := mul_nonneg (sub_nonneg.mpr ht') hr
  apply le_trans (b := (1 - t)*ρ / (1 - ρ*t))
  · rw [div_le_div_iff₀ (by positivity) ha]
    linarith only [h,mul_nonneg hu.le hb]
  · rw [div_le_iff₀ ha]
    unfold share
    linarith only [mul_nonneg (sq_nonneg (ρ*t)) (sub_nonneg.mpr hr'.le)]

/-- Gain correction from occupancy of the removal complex in the reference state. -/
theorem equilibrium_share (k : Fin 11 → ℝ) (m E R ρ u : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E) (hR : 0 < R)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (l : Potential (freeze k x hk hx.1) (k 10))
    (hρ : x 6 + E ≤ ρ * R) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hu : 0 < u) :
    let v := l.rate * x 3 / x 4
    v / (m + u + v) ≤ share ρ (x 7 / E) := by
  intro v
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun tx 0
  have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
  have hpos := hx.1
  have hv : 0 ≤ v := div_nonneg (mul_nonneg l.nonneg (hpos 3).le) (hpos 4).le
  have ht : x 7 / E ≤ 1 := (div_le_one hE).mpr
    (by linarith [hpos 0,hpos 1,hpos 2,hpos 3,hpos 5])
  apply share_le m u v ρ (x 7 / E) hm hu hv hρ₀ hρ₁ (div_nonneg (hpos 7).le hE.le) ht
  have h₁ := (l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le) x
    (fun i => (hpos i).le) tx).1
  have h₂ : l.rate * E ≤ m * (ρ * R) := by
    rw [potential_rate k m E R x hk hx l tx]
    exact mul_le_mul_of_nonneg_left (by unfold Potential.W; linarith only [h₁,hρ]) hm
  have h₃ : x 3 ≤ (1-x 7 / E) * E := by
    rw [sub_mul,div_mul_cancel₀ _ hE.ne']
    linarith [hpos 0,hpos 1,hpos 2,hpos 5]
  have h₄ : (1 - ρ)*R ≤ x 4 := by linarith [hpos 0,hpos 1,hpos 2,hpos 3]
  have heq : v * x 4 = l.rate * x 3 := div_mul_cancel₀ _ (hpos 4).ne'
  apply le_of_mul_le_mul_right _ hR
  linarith only [mul_le_mul_of_nonneg_left h₄ hv, heq,mul_le_mul_of_nonneg_left h₃ l.nonneg,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr ht)]

/-- Nonlinear part of the removal input. -/
def errorH (x y : Fin 8 → ℝ) := (y 0 - x 0) / x 0 * (y 6 - x 6)

/-- Nonlinear part of the transfer input. -/
def errorP (x y : Fin 8 → ℝ) := (y 3 - x 3) / x 3 * (x 4 - y 4)

/-- Exact first-order filter equation, in the normalization of feedback_window. -/
theorem filter_equation (k : Fin 11 → ℝ) (m E R : ℝ) (x y : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hx : Growth.PositiveSteady k m E R x)
    (tx : envzCons x = ![E, R]) (ty : envzCons y = ![E, R])
    (l : Potential (freeze k x hk hx.1) (k 10)) :
    let u := k 8 * ((k 10 + l.rate) / (k 9 + k 10)) * x 0
    let v := l.rate * x 3 / x 4
    let D := m + u + v
    l.W (Phase.velocity k m E R y) = -D * (l.W y - l.W x +
      (u / D * (l.L y - l.L x + errorH x y) + v / D * (l.M y - l.M x + errorP x y))) := by
  intro u v D
  have hu : 0 < u := mul_pos (mul_pos (hk 8) (div_pos
    (add_pos_of_pos_of_nonneg (hk 10) l.nonneg) (add_pos (hk 9) (hk 10)))) (hx.1 0)
  have hv : 0 ≤ v := div_nonneg (mul_nonneg l.nonneg (hx.1 3).le) (hx.1 4).le
  have hd : D ≠ 0 := (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos hm hu) hv).ne'
  have h := potential_balance k m E R x y hk hx.1 l ty
  rw [potential_rate k m E R x hk hx l tx] at h
  have ha : u * (l.W y - l.W x + (l.L y - l.L x + errorH x y)) =
      k 8 * ((k 10 + l.rate) / (k 9 + k 10)) * y 0 * (y 6 - x 6) := by
    unfold Potential.W errorH u
    have := (hx.1 0).ne'
    field_simp
    ring
  have hb : v * (l.W y - l.W x + (l.M y - l.M x + errorP x y)) =
      -(l.rate * y 3 / x 4 * (y 4 - x 4)) := by
    have r₁ : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
    have r₂ : y 4 + y 5 + y 6 + y 7 = R := congrFun ty 1
    have eq : l.W y - l.W x + (l.M y - l.M x + errorP x y) = x 4 - y 4 + errorP x y := by
      unfold Potential.W Potential.M
      linarith only [r₁,r₂]
    rw [eq]
    unfold v errorP
    have := (hx.1 3).ne'
    have := (hx.1 4).ne'
    field_simp
    ring
  rw [neg_mul,mul_add,mul_add D (u / D * _),← mul_assoc D (u / D),
    ← mul_assoc D (v / D),mul_div_cancel₀ _ hd,mul_div_cancel₀ _ hd]
  unfold D
  linarith only [h,ha,hb]


variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Multiplying a real observable by a nonnegative scalar scales its window norm. -/
theorem size_smul (ν : MeasureTheory.Measure Y) [MeasureTheory.IsFiniteMeasure ν]
    (a : ℝ) (f : C(Y, ℝ)) (ha : 0 ≤ a) : size ν (a • f) = a * size ν f := by
  rw [size,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
  rfl

/-- Finite-time bound for both physical inputs, expressed in terms of
sensor deviations and multiplicative errors. -/
theorem feedback_share (k : Fin 11 → ℝ) (m E R J₀ : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (l : Potential (freeze k x hk hx.1) (k 10))
    (hj : l.rate * x 3 / x 4 /
      (m + k 8 * ((k 10 + l.rate) / (k 9 + k 10)) * x 0 + l.rate * x 3 / x 4) ≤ J₀)
    (y : C(Y, Fin 8 → ℝ)) (ty : ∀ z, envzCons (y z) = ![E, R])
    (a b N : ℝ) (ha : 1 / x 6 ≤ a) (hb : 1 / x 4 ≤ b)
    (hn : 0 ≤ N) (hN : a ^ 2 + b ^ 2 ≤ N ^ 2)
    (L M A P : C(Y, ℝ))
    (hL : ∀ z, L z = l.L (y z) - l.L x) (hM : ∀ z, M z = l.M (y z) - l.M x)
    (hA : ∀ z, A z = errorH x (y z)) (hP : ∀ z, P z = errorP x (y z)) :
    ∃ C : C(Y × Y, ℝ), (∀ z, y z = x → C (z,z) = 0) ∧ ∀ (γ : C(ℝ, Y)) (s t : ℝ), s ≤ t →
      (∀ r ∈ Set.Ioo s t, ∀ i, HasDerivAt (fun u => y (γ u) i)
        (Phase.velocity k m E R (y (γ r)) i) r) →
      let ν := Phase.occupation γ s t
      energy s t (fun r => inputH x (y (γ r))) + energy s t (fun r => inputP x (y (γ r))) ≤
        a * (size ν L + J₀ * (size ν (M - L) + size ν P)) +
        b * (size ν M + size ν P + size ν (M - L)) + N * size ν A + C (γ s, γ t) := by
  let u := k 8 * ((k 10 + l.rate) / (k 9 + k 10)) * x 0
  let v := l.rate * x 3 / x 4
  let D := m + u + v
  let W : C(Y, ℝ) := ⟨fun z => l.W (y z) - l.W x,by
    unfold Potential.W Potential.L
    fun_prop⟩
  have hu : 0 < u := mul_pos (mul_pos (hk 8) (div_pos
    (add_pos_of_pos_of_nonneg (hk 10) l.nonneg) (add_pos (hk 9) (hk 10)))) (hx.1 0)
  have hv : 0 ≤ v := div_nonneg (mul_nonneg l.nonneg (hx.1 3).le) (hx.1 4).le
  have hd : 0 < D := add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos hm hu) hv
  have hsum : u / D + v / D ≤ 1 := by
    rw [← add_div,div_le_one hd]
    unfold D
    linarith
  have ha₀ := div_nonneg zero_le_one (hx.1 6).le
  have hb₀ := (one_div_pos.mpr (hx.1 4)).le
  refine ⟨⟨fun z => (a+b)*(‖W z.1‖ / Real.sqrt D),by fun_prop⟩,?_,?_⟩
  · intro z hz
    simp [W,hz]
  intro γ s t hst hdy ν
  have ht := feedback_window γ s t hst W L M A P D (u/D) (v/D) _ a b N hd
    (div_nonneg hu.le hd.le) (div_nonneg hv hd.le) hsum hj (ha₀.trans ha) (hb₀.trans hb) hn hN
    (by
      intro r hr
      rw [hL,hM,hA,hP]
      have eq := filter_equation k m E R x (y (γ r)) hk hm hx tx (ty _) l
      have hh := (l.derivative (fun u => y (γ u)) _ r (hdy r hr)).sub_const (l.W x)
      rw [eq] at hh
      exact hh)
  apply le_trans _ ht
  let U : C(Y, ℝ) := ⟨fun z => inputH x (y z),by unfold inputH; fun_prop⟩
  let V : C(Y, ℝ) := ⟨fun z => inputP x (y z),by unfold inputP; fun_prop⟩
  have h₁ : U = (1 / x 6) • (W + L + A) := by
    ext1 z
    simp only [U,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.add_apply,hL,hA,W,
      ContinuousMap.coe_mk,Potential.W,inputH,errorH]
    have := (hx.1 0).ne'
    field_simp
    ring
  have h₂ : V = (1 / x 4) • (W + M + P) := by
    ext1 z
    have ex : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
    have ey : y z 4 + y z 5 + y z 6 + y z 7 = R := congrFun (ty z) 1
    have hh : W z + M z = x 4 - y z 4 := by
      rw [hM]
      simp only [W,ContinuousMap.coe_mk,Potential.W,Potential.M]
      linarith
    simp only [V,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.add_apply,hh,hP,
      ContinuousMap.coe_mk,inputP,errorP]
    have := (hx.1 3).ne'
    field_simp
    ring
  change energy s t (fun r => U (γ r)) + energy s t (fun r => V (γ r)) ≤ _
  rw [← size_path γ s t hst U,← size_path γ s t hst V,h₁,h₂,size_smul _ _ _ ha₀,
    size_smul _ _ _ hb₀]
  exact add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

theorem physical_feedback (k : Fin 11 → ℝ) (m E R ρ : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E) (hR : 0 < R)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (l : Potential (freeze k x hk hx.1) (k 10))
    (hρ : x 6 + E ≤ ρ * R) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (y : C(Y, Fin 8 → ℝ)) (ty : ∀ z, envzCons (y z) = ![E, R])
    (a b N : ℝ) (ha : 1 / x 6 ≤ a) (hb : 1 / x 4 ≤ b)
    (hn : 0 ≤ N) (hN : a ^ 2 + b ^ 2 ≤ N ^ 2)
    (L M A P : C(Y, ℝ))
    (hL : ∀ z, L z = l.L (y z) - l.L x) (hM : ∀ z, M z = l.M (y z) - l.M x)
    (hA : ∀ z, A z = errorH x (y z)) (hP : ∀ z, P z = errorP x (y z)) :
    ∃ C : C(Y × Y, ℝ), (∀ z, y z = x → C (z,z) = 0) ∧ ∀ (γ : C(ℝ, Y)) (s t : ℝ), s ≤ t →
      (∀ r ∈ Set.Ioo s t, ∀ i, HasDerivAt (fun u => y (γ u) i)
        (Phase.velocity k m E R (y (γ r)) i) r) →
      let ν := Phase.occupation γ s t
      energy s t (fun r => inputH x (y (γ r))) + energy s t (fun r => inputP x (y (γ r))) ≤
        a * (size ν L + share ρ (x 7 / E) * (size ν (M - L) + size ν P)) +
        b * (size ν M + size ν P + size ν (M - L)) + N * size ν A + C (γ s, γ t) := by
  apply feedback_share k m E R _ x hk hm hx tx l _ y ty a b N ha hb hn hN L M A P hL hM hA hP
  exact equilibrium_share k m E R ρ _ x hk hm hE hR hx tx l hρ hρ₀ hρ₁
    (mul_pos (mul_pos (hk 8) (div_pos (add_pos_of_pos_of_nonneg (hk 10) l.nonneg)
      (add_pos (hk 9) (hk 10)))) (hx.1 0))


end LeanTheory.CRN.Design.Sensor
