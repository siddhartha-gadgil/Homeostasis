/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZSecant
public import LeanTheory.Design.EnvZLog

/-! # Tracking by scalar functions of the ADP pool

A Lipschitz selection with prescribed pointwise errors replaces implicit
stationary branches. Apply the same construction to the capped logarithm.
-/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Phase

open scoped Topology

/-- An observable f can be approximated by a scalar function of x with
slope bound L and pointwise error e. -/
def Tracks {Y : Type*} (x f : Y → ℝ) (L : ℝ) (e : Y → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ a b, |g a - g b| ≤ L * |a - b|) ∧ ∀ y, |f y - g (x y)| ≤ e y

/-- McShane's infimum construction with an error interval at each data point.
There is no common additive error floor, even where the interval shrinks to a point. -/
theorem tracks_of_pairwise {Y : Type*} [Nonempty Y] (x f : Y → ℝ) (L : ℝ) (e : Y → ℝ)
    (hl : 0 ≤ L) (h : ∀ a b, |f a - f b| ≤ L * |x a - x b| + e a + e b) :
    Tracks x f L e := by
  let F := fun t z => f z + e z + L * |t - x z|
  let g := fun t => sInf (Set.range (F t))
  have lower (a : Y) (t : ℝ) : ∀ b, f a - e a - L * |x a - t| ≤ F t b := by
    intro b
    unfold F
    linarith only [(le_abs_self _).trans (h a b),
      mul_le_mul_of_nonneg_left (abs_sub_le (x a) t (x b)) hl]
  have upper (t : ℝ) (b : Y) : g t ≤ F t b := by
    apply csInf_le _ (Set.mem_range_self b)
    exact ⟨_, Set.forall_mem_range.mpr (lower b t)⟩
  have diff (s t : ℝ) : g s - g t ≤ L * |s - t| := by
    rw [sub_le_comm]
    apply le_csInf (Set.range_nonempty _)
    rw [Set.forall_mem_range]
    intro b
    have hu := upper s b
    unfold F at hu ⊢
    linarith only [hu, mul_le_mul_of_nonneg_left (abs_sub_le s t (x b)) hl]
  refine ⟨g, fun a b => abs_sub_le_iff.mpr
    ⟨diff a b, (abs_sub_comm b a) ▸ diff b a⟩, fun a => ?_⟩
  have h₁ : f a - e a - L * |x a - x a| ≤ g (x a) :=
    le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr (lower a (x a)))
  have h₂ := upper (x a) a
  simp only [F, sub_self, abs_zero, mul_zero] at h₁ h₂
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- The total ADP-containing pool X. -/
def poolX (y : Fin 8 → ℝ) : ℝ := y 0 + y 7

/-- Size of the four reaction velocities, excluding the level of X. -/
def speed (k : Fin 11 → ℝ) (m E R : ℝ) (y : Fin 8 → ℝ) : ℝ :=
  ‖(observed k m E R y).2‖

/-- Observed distance is controlled by the change of X and both speeds. -/
theorem observed_le (k : Fin 11 → ℝ) (m E R : ℝ) (y z : Fin 8 → ℝ) :
    ‖observed k m E R y - observed k m E R z‖ ≤
      |poolX y - poolX z| + speed k m E R y + speed k m E R z := by
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, add_assoc]
  apply max_le
  · exact le_add_of_nonneg_right (add_nonneg (norm_nonneg _) (norm_nonneg _))
  · exact (norm_sub_le _ _).trans (le_add_of_nonneg_left (abs_nonneg _))


/-- The second tracked coordinate is the difference a−y. -/
def deficit (y : Fin 8 → ℝ) : ℝ := y 0 - y 6

/-- There are simultaneous approximants to free EnvZ and a−y on any set of
states in the coefficient neighborhood. Their errors vanish with the speed. -/
theorem pool_tracking {K : Set Rates} (hK : IsCompact K) (hne : K.Nonempty)
    (hp : ∀ p ∈ K, admissible p) :
    ∃ L : ℝ, 0 < L ∧ ∀ p ∈ K, ∃ N ∈ 𝓝 p,
    ∀ (k : Fin 11 → ℝ) (m E R : ℝ) {Y : Type*} [Nonempty Y] (y : Y → Fin 8 → ℝ),
      k 0 ≠ 0 → (∀ a, envzCons (y a) = ![E, R]) → (∀ a, coefficients k m (y a) ∈ N) →
      let x := fun a => poolX (y a)
      let e := fun a => L * speed k m E R (y a)
      Tracks x (fun a => y a 1) L e ∧ Tracks x (fun a => deficit (y a)) (1 + L) e := by
  obtain ⟨L, hl, h⟩ := secant_uniform hK hne hp
  refine ⟨L, hl, fun p hpk => ?_⟩
  obtain ⟨N, hn, hN⟩ := h p hpk
  refine ⟨N, hn, ?_⟩
  intro k m E R Y _ y ha hy hk x e
  have bound (a b : Y) : ‖pools (y a) - pools (y b)‖ ≤
      L * |x a - x b| + e a + e b := by
    refine (hN k m E R _ _ ha (hy a) (hy b) (hk a) (hk b)).trans ?_
    simpa only [mul_add] using mul_le_mul_of_nonneg_left (observed_le k m E R (y a) (y b)) hl.le
  constructor
  · apply tracks_of_pairwise _ _ _ _ hl.le
    intro a b
    have hh := bound a b
    rw [Prod.norm_def, Prod.fst_sub, Real.norm_eq_abs] at hh
    exact (le_max_left _ _).trans hh
  · apply tracks_of_pairwise _ _ _ _ (by positivity)
    intro a b
    have hh := bound a b
    simp only [Prod.norm_def, Prod.snd_sub, Prod.fst_sub, Real.norm_eq_abs, max_le_iff] at hh
    have hu : |(y a 6 + y a 7) - (y b 6 + y b 7)| ≤ L * |x a - x b| + e a + e b :=
      hh.2.2.2.2
    rw [show deficit (y a) - deficit (y b) =
      (x a - x b) - ((y a 6 + y a 7) - (y b 6 + y b 7)) by unfold deficit x poolX; ring]
    exact (abs_sub _ _).trans (by linarith only [hu])

/-- Turn a tracking function back into a pairwise estimate. -/
theorem Tracks.diff {Y : Type*} {x f : Y → ℝ} {L : ℝ} {e : Y → ℝ}
    (h : Tracks x f L e) (a b : Y) : |f a - f b| ≤ L * |x a - x b| + e a + e b := by
  obtain ⟨g, hg, hfg⟩ := h
  have hh := hfg b
  rw [abs_sub_comm] at hh
  linarith only [abs_sub_le (f a) (g (x a)) (f b), abs_sub_le (g (x a)) (g (x b)) (f b),
    hfg a, hh, hg (x a) (x b)]


/-- Tracking the capped logarithm directly on the given set of states.
No positive-root selection or stationary-branch differentiation is involved. -/
theorem cap_tracking {Y : Type*} [Nonempty Y] (x z d a j da e : Y → ℝ)
    (A k M B K C L J : ℝ) (ha : 0 < A) (hk : 0 < k) (hm : 0 < M)
    (hb : 0 ≤ B) (hK : 0 ≤ K) (hl : 0 ≤ L) (hJ : 0 < J)
    (hz : Tracks x z L e) (hd : Tracks x d (1 + L) e)
    (hpos : ∀ y, 0 < a y) (hj : ∀ y, J ≤ j y)
    (hsrc : ∀ y, j y = B * z y + K * x y)
    (he : ∀ y, da y = j y - C * a y - k * a y * (a y - d y)) :
    Tracks x (fun y => capped A k M (a y))
      (M / J * (1 + L) + A / (k * J) * (B * L + K))
      (fun y => M / J * (e y + |da y / (k * a y)|) + A / (k * J) * (B * e y)) := by
  apply tracks_of_pairwise _ _ _ _ (by positivity)
  intro y w
  have eq (i : Y) : a i - j i / (k * a i) = d i - C / k - da i / (k * a i) := by
    rw [he i]
    have hi := hpos i
    field_simp
    ring
  have h₁ : |(a y - j y / (k * a y)) - (a w - j w / (k * a w))| ≤
      (1 + L) * |x y - x w| + e y + e w + (|da y / (k * a y)| + |da w / (k * a w)|) := by
    rw [eq y, eq w, show d y - C / k - da y / (k * a y) - (d w - C / k - da w / (k * a w)) =
      d y - d w - (da y / (k * a y) - da w / (k * a w)) by ring]
    exact (abs_sub _ _).trans (add_le_add (hd.diff y w) (abs_sub _ _))
  have h₂ : |j y - j w| ≤ B * (L * |x y - x w| + e y + e w) + K * |x y - x w| := by
    rw [hsrc y, hsrc w, show B * z y + K * x y - (B * z w + K * x w) =
      B * (z y - z w) + K * (x y - x w) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg hK]
    exact add_le_add (mul_le_mul_of_nonneg_left (hz.diff y w) hb) le_rfl
  refine (capped_lipschitz A k M _ _ _ _ J ha hk hm (hpos y) (hpos w) hJ
    (hj y) (hj w)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ M / J by positivity),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ A / (k * J) by positivity)]

end LeanTheory.CRN.Design.Phase
