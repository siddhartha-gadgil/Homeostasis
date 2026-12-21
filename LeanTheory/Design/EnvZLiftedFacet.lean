/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZLiftedJoint

/-! # Exclusion of compact excursions by a joint maximum -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy.Center

open Phase Sensor Set Real

variable {k : Fin 11 → ℝ} {m E R : ℝ} {θ U : ℝ} {y : State}

structure JointTest (k : Fin 11 → ℝ) (θ c : ℝ) : Prop where
  hc : 1 ≤ c
  ht : c * θ ≤ 1
  hθ : 0 ≤ θ
  half : 2 * θ ≤ 1
  beta : 2 * θ ≤ β k
  exit : 2 * (k 8 * Growth.Y k) ≤ c * (k 9 + k 10)

variable {c : ℝ}

theorem facet_strict (hk : ∀ i, 0 < k i) (ht : JointTest k θ c)
    {g v b l a s r : ℝ} (hg : 0 ≤ g) (hv : 0 ≤ v)
    (hb : 0 ≤ b) (hi : 8 * b ≤ k 9 + k 10)
    (hl : (1 + c) * (4 * b * β k) < l)
    (x : State) (hu : 0 < U) (h : ∀ j, |row k θ x j| ≤ U)
    (i : Row) (hs : |s| = 1) (hr : |r| = 1)
    (he : s * row k θ x i = U) (hr' : r * row k θ x 4 = |row k θ x 4|)
    (ha : 0 ≤ a) (hac : a ≤ c)
    (hd : a * max 0 (|row k θ x 4| - θ * U) = c * max 0 (|row k θ x 4| - θ * U))
    (ha' : a * (|row k θ x 4| - θ * U) = c * max 0 (|row k θ x 4| - θ * U)) :
    let F := fun j => field k θ g v (row k θ x) j - b * (β k * x 6)
    (1 - a * θ) * (s * F i) + a * (r * F 4) < l * cap c θ U |row k θ x 4| := by
  intro F
  let z := b * (β k * x 6)
  let d := max 0 (|row k θ x 4| - θ * U)
  have h₀ : 0 ≤ d := le_max_left _ _
  have h₁ : s * row k θ x 4 ≤ θ * U + d := by
    linarith only [sign_le hs (row k θ x 4),le_max_right 0 (|row k θ x 4| - θ * U)]
  have h₂ := signed_bound hk ht.hθ (by linarith only [ht.half]) hg hv
    (fun j => s * row k θ x j) (fun j => (sign_le hs _).trans (h j)) i he h₀ h₁ hu.le
  rw [scale_field] at h₂
  have h₃ : |z| ≤ 4 * b * β k * U + 2 * b * d := by
    unfold z
    rw [abs_mul,abs_of_nonneg hb]
    linarith only [mul_le_mul_of_nonneg_left (joint_forcing hk ht.hθ ht.half ht.beta x hu.le h) hb]
  have hc := zero_le_one.trans ht.hc
  have hl' := le_trans (mul_nonneg (add_nonneg zero_le_one hc)
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hb) (coeff hk).2.2.1.le)) hl.le
  apply joint_strict ht.hc ha hac ht.ht ht.hθ hu h₀ hd
    (mul_pos (hk 8) (Growth.Y_pos hk)).le ht.exit hb hi (abs_nonneg z) h₃ hl hl'
  · unfold F
    linarith only [h₂,sign_le hs (-z),abs_neg z]
  have hh : r * row k θ x 2 ≤ U := (sign_le hr _).trans (h 2)
  have he' : a * (r * row k θ x 4 - θ * U) = a * d := by rw [hr',ha',hd]
  have hz : -(r * z) ≤ |z| := by simpa using sign_le hr (-z)
  change a * (r * ((k 9 + k 10) * (θ * row k θ x 2 - row k θ x 4) - z)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg ha
    (mul_nonneg (add_pos (hk 9) (hk 10)).le ht.hθ)),mul_le_mul_of_nonneg_left hz ha,
    congrArg (fun u => (k 9 + k 10) * u) he']


def factor (k : Fin 11 → ℝ) (w : ℝ) (x : State) := exp (-(w * D k x))

theorem joint_attract (hk : ∀ i, 0 < k i) (ht : JointTest k θ c)
    (hy : Growth.PositiveSteady k m E R y) (htot : envzCons y = ![E, R])
    (ho : y 6 = θ * Growth.Y k) (w : ℝ)
    (hl : ∀ S, Core k m E R S → ∀ x ∈ S,
      8 * (k 8 * x 0) ≤ k 9 + k 10 ∧
      (1 + c) * (4 * (k 8 * x 0) * β k) < m + w * D k (velocity k m E R x)) :
    Attractor k m E R y := by
  intro S hS _ z hz
  have hc := zero_le_one.trans ht.hc
  let X := fun u : State => row k θ (u-y)
  let V := fun (u : State) (j : Row) => factor k w u * cap c θ |X u j| |X u 4|
  have hp (u) : 0 < factor k w u := exp_pos _
  have aux (j : Row) := hS.compact.exists_isMaxOn ⟨z,hz⟩
    (f := fun u => V u j) (show Continuous (fun u => V u j) by
      fin_cases j <;> norm_num [V,X,factor,cap,row,D,lift,H,A,Z,T,Cut.total] <;>
        fun_prop).continuousOn
  choose p hpS hmax using aux
  obtain ⟨j,hj⟩ := Finite.exists_max (fun j => V (p j) j)
  let x := p j
  have hx : x ∈ S := hpS j
  obtain ⟨i,hi⟩ := Finite.exists_max (fun i => |X x i|)
  let U := |X x i|
  have top (u : State) (hu : u ∈ S) (n : Row) : V u n ≤ V x i :=
    ((hmax n hu).trans (hj n)).trans
      (mul_le_mul_of_nonneg_left (cap_mono hc ht.ht (hi j)) (hp x).le)
  have hclass (u : State) (hu : u ∈ S) : envzCons (u-y) = 0 := by
    rw [map_sub,hS.totals u hu,htot,sub_self]
  rcases le_or_gt U 0 with hU|hU
  · have hh := abs_nonpos_iff.mp ((hi 4).trans hU)
    have hzero := abs_nonpos_iff.mp hU
    apply sub_eq_zero.mp
    apply injective hk (show θ < 1 by linarith only [ht.half]) _ (hclass z hz)
    intro n
    have hv := top z hz n
    simp only [V,cap,hh,hzero,abs_zero,mul_zero,sub_zero,max_self,add_zero] at hv
    exact abs_nonpos_iff.mp ((le_add_of_nonneg_right
      (mul_nonneg hc (le_max_left _ _))).trans (nonpos_of_mul_nonpos_right hv (hp z)))
  obtain ⟨s,hs,hs'⟩ := sign_choice (X x i)
  obtain ⟨r,hr,hr'⟩ := sign_choice (X x 4)
  obtain ⟨a,ha,hac,hd,ha'⟩ := active (h := |X x 4|) hc θ U
  let L := fun d => (1 - a * θ) * (s * row k θ d i) + a * (r * row k θ d 4)
  have he : L (x-y) = cap c θ U |X x 4| := by
    change (1 - a * θ) * (s * X x i) + a * (r * X x 4) = _
    rw [hs',hr']
    unfold cap U
    linarith only [ha']
  obtain ⟨g,hg,hcl,dg⟩ := hS.lift x hx
  have hloc : IsLocalMax (fun t => factor k w (g t) * L (g t-y)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    dsimp only
    rw [hg,he]
    apply le_trans _ (top _ (hcl t) i)
    apply mul_le_mul_of_nonneg_left _ (hp _).le
    have hw := sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hac ht.hθ).trans ht.ht)
    exact (add_le_add (mul_le_mul_of_nonneg_left (sign_le hs _) hw)
      (mul_le_mul_of_nonneg_left (sign_le hr _) ha)).trans (cap_line hc ha hac _ _)
  have htlt : HasDerivAt (fun t => factor k w (g t))
      (factor k w (g 0) * -(w * D k (velocity k m E R (g 0)))) 0 :=
    (((derivatives k (dg 0)).1.const_mul w).neg).exp
  have dl : HasDerivAt (fun t => L (g t-y)) (L (velocity k m E R (g 0))) 0 :=
    (((deriv k θ i ((dg 0).sub_const y)).const_mul s).const_mul _).add
      (((deriv k θ 4 ((dg 0).sub_const y)).const_mul r).const_mul _)
  have hz' := hloc.hasDerivAt_eq_zero (htlt.mul dl)
  simp only [hg] at hz'
  have hd' : L (velocity k m E R x) = w * D k (velocity k m E R x) * L (x-y) := by
    apply mul_left_cancel₀ (hp x).ne'
    linarith only [hz']
  have eqn (n : Row) := evolution (m := m) (E := E) (R := R) hk x y (hclass x hx) ho n
  simp only [show velocity k m E R y = 0 from funext hy.2,sub_zero] at eqn
  have hn := hS.nonneg x hx
  obtain ⟨hb,hl'⟩ := hl S hS x hx
  have hlt := facet_strict hk ht (mul_nonneg (hk 5).le (hn 4)) (mul_pos (hk 5) (hy.1 3)).le
    (mul_nonneg (hk 8).le (hn 0)) hb hl' (x-y) hU hi i hs hr hs' hr' ha hac hd ha'
  dsimp only at hlt
  change L (velocity k m E R x) = _ at hd'
  rw [he] at hd'
  unfold L at hd' he
  rw [eqn i,eqn 4] at hd'
  exfalso
  linarith only [hlt,hd',congrArg (fun v => m * v) he]

end LeanTheory.CRN.Design.Critical.Copy.Center
