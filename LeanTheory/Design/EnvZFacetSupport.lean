/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZFacetCost

/-! # Linear tests supporting the piecewise norm at a maximum -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy.Center.Facet

open Phase Sensor Set Real Energy


variable {k : Fin 11 → ℝ} {m E R θ ρ : ℝ} {x y : State}

def size (k : Fin 11 → ℝ) (θ ρ : ℝ) (d : State) (i : Row) :=
  let X := row k θ d
  max (2 * |d 7|) (|X i| + ρ * max (θ * |X i|) |X 4|)

def cost (k : Fin 11 → ℝ) (ρ : ℝ) := 2 * (1 + ρ) * k 8 * β k

theorem lower (c : Regime k E θ ρ y) (d : State) (i : Row) :
    |row k θ d i| ≤ size k θ ρ d i :=
  le_trans (le_add_of_nonneg_right (mul_nonneg c.pos.le
    (le_max_of_le_right (abs_nonneg _)))) (le_max_right _ _)

theorem touch (hm : 0 < m) (hk : ∀ i, 0 < k i) (c : Regime k E θ ρ y)
    (hy : Growth.PositiveSteady k m E R y) (hx : 0 ≤ x) (ht : envzCons x = ![E, R])
    (i : Row) (htop : ∀ j, size k θ ρ (x - y) j ≤ size k θ ρ (x - y) i) :
    ∃ J : State → ℝ, (∀ d, J d ≤ size k θ ρ d i) ∧ J (x - y) = size k θ ρ (x - y) i ∧
      (∀ (g : ℝ → State) (v : State), HasDerivAt g v 0 → HasDerivAt (fun t => J (g t)) (J v) 0) ∧
      J (velocity k m E R x) ≤ (cost k ρ * x 0 - m) * size k θ ρ (x - y) i := by
  let X := row k θ (x - y)
  let B := size k θ ρ (x - y) i
  have h (j) := (lower c (x - y) j).trans (htop j)
  have hh : 2 * |(x - y) 7| ≤ B := le_max_left _ _
  have hb := (abs_nonneg _).trans (h 0)
  have hρ := c.pos
  have hβ := (coeff hk).2.2.1
  have hp : 0 ≤ cost k ρ * x 0 := mul_nonneg (mul_pos
    (mul_pos (mul_pos (by norm_num) (add_pos zero_lt_one hρ)) (hk 8)) hβ).le (hx 0)
  rcases hh.eq_or_lt with ha|ha
  · obtain ⟨s,hs,he⟩ := choose_sign ((x - y) 7)
    refine ⟨fun d => 2 * (s * d 7),fun d => (mul_le_mul_of_nonneg_left
      (support_sign s _ hs) (by norm_num : (0:ℝ) ≤ 2)).trans (le_max_left _ _),
      by dsimp only; rw [he]; exact ha,
      fun g v hg => (((hasDerivAt_pi.mp hg) 7).const_mul s).const_mul 2,?_⟩
    have hu := complex hk c hy hx ht hs h ha (by rw [he]; exact ha)
    linarith only [hu,mul_nonneg hp hb]
  have he : B = |X i| + ρ * max (θ * |X i|) |X 4| := by
    exact max_eq_right (le_of_not_ge fun h' => ha.ne (max_eq_left h').symm)
  have hrow (j) : |X j| ≤ |X i| := by
    by_contra! hn
    have hu := max_le_max (mul_le_mul_of_nonneg_left hn.le c.low) (le_refl |X 4|)
    exact (not_lt_of_ge ((le_max_right _ _).trans (htop j)))
      (he.trans_lt (add_lt_add_of_lt_of_le hn (mul_le_mul_of_nonneg_left hu hρ.le)))
  obtain ⟨s,hs,hi⟩ := choose_sign (X i)
  obtain ⟨t,ht',h₄⟩ := choose_sign (X 4)
  let g := k 5 * x 4
  let v := k 5 * y 3
  let F := 2 * k 8 * x 0 * β k * B
  have hf : 0 ≤ F := mul_nonneg (mul_nonneg
    (mul_nonneg (mul_pos (by norm_num) (hk 8)).le (hx 0)) hβ.le) hb
  have hz (a : ℝ) (ha' : |a| = 1) :
      -(a * (k 8 * x 0 * (β k * (x - y) 6))) ≤ F := by
    apply (neg_le_abs _).trans
    rw [abs_mul,ha',one_mul,abs_mul,abs_of_nonneg (mul_nonneg (hk 8).le (hx 0)),
      abs_mul,abs_of_pos hβ]
    unfold F
    linarith only [mul_le_mul_of_nonneg_left (physical hk c (x - y) h hh).1
      (mul_nonneg (mul_nonneg (hk 8).le (hx 0)) hβ.le)]
  have rate : cost k ρ * x 0 * B = (1 + ρ) * F := by unfold cost F; ring
  let Y := row k θ (velocity k m E R x)
  have ev (j : Row) : Y j = field k θ g v X j - k 8 * x 0 * (β k * (x - y) 6) - m * X j := by
    have hv := evolution (m := m) (E := E) (R := R) hk x y
      (by rw [map_sub,ht,equilibrium_totals hm y hy.2,sub_self]) c.out j
    rw [show velocity k m E R y = 0 from funext hy.2,sub_zero] at hv
    exact hv
  have hw := field_bound hk (mul_nonneg (hk 5).le (hx 4)) (mul_pos (hk 5) (hy.1 3)).le
    c.low c.below.le X i hs hi hrow
  change s * field k θ g v X i ≤ _ at hw
  have hw' : s * Y i + m * |X i| ≤
      k 8 * Growth.Y k * max 0 (|X 4| - θ * |X i|) + F := by
    rw [ev i]
    linarith only [hw,hz s hs,congrArg (fun z => m * z) hi]
  rcases le_total |X 4| (θ * |X i|) with hd|hd
  · rw [max_eq_left hd] at he
    rw [max_eq_left (sub_nonpos.mpr hd)] at hw'
    refine ⟨fun d => (1 + ρ * θ) * (s * row k θ d i),?_,?_,
      fun g v hg => ((deriv k θ i hg).const_mul s).const_mul _,?_⟩
    · intro d
      apply le_trans _ (le_max_right _ _)
      have ht₀ := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hρ.le c.low)
      linarith only [mul_le_mul_of_nonneg_left (support_sign s (row k θ d i) hs) ht₀.le,
        mul_le_mul_of_nonneg_left (le_max_left (θ * |row k θ d i|) |row k θ d 4|) hρ.le]
    · change (1 + ρ * θ) * (s * X i) = B
      rw [hi,he]; ring
    change (1 + ρ * θ) * (s * Y i) ≤ (cost k ρ * x 0 - m) * B
    linarith only [mul_le_mul_of_nonneg_left hw'
      (add_nonneg zero_le_one (mul_nonneg hρ.le c.low)),rate,
      congrArg (fun z => m * z) he,
      mul_le_mul_of_nonneg_left c.below.le (mul_nonneg hρ.le hf)]
  rw [max_eq_right hd] at he
  rw [max_eq_right (sub_nonneg.mpr hd)] at hw'
  refine ⟨fun d => s * row k θ d i + ρ * (t * row k θ d 4),?_,?_,
    fun g v hg => ((deriv k θ i hg).const_mul s).add
      (((deriv k θ 4 hg).const_mul t).const_mul ρ),?_⟩
  · intro d
    exact (add_le_add (support_sign s _ hs) (mul_le_mul_of_nonneg_left
      ((support_sign t _ ht').trans (le_max_right _ _)) hρ.le)).trans (le_max_right _ _)
  · change s * X i + ρ * (t * X 4) = B
    rw [hi,h₄,he]
  have hu : t * Y 4 + m * |X 4| ≤
      (k 9 + k 10) * (θ * |X i| - |X 4|) + F := by
    rw [ev 4,show field k θ g v X 4 = (k 9 + k 10) * (θ * X 2 - X 4) by norm_num [field]]
    linarith only [hz t ht',mul_le_mul_of_nonneg_left ((support_sign t _ ht').trans (hrow 2))
      (mul_nonneg (add_pos (hk 9) (hk 10)).le c.low),
      congrArg (fun z => (k 9 + k 10 + m) * z) h₄]
  change s * Y i + ρ * (t * Y 4) ≤ (cost k ρ * x 0 - m) * B
  linarith only [hw',mul_le_mul_of_nonneg_left hu hρ.le,rate,congrArg (fun z => m * z) he,
    congrArg (fun z => z * (|X 4| - θ * |X i|)) c.matchRate]

end LeanTheory.CRN.Design.Critical.Copy.Center.Facet
