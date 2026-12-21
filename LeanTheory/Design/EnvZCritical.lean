/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZUniform
public import LeanTheory.Design.EnvZScaling

/-! # Critical regulator abundance and the fully phosphorylated boundary -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical

open Phase Sensor Filter Set
open scoped Topology

/-- State with no further phosphate acceptor. -/
def corner (E R : ℝ) : Fin 8 → ℝ := ![0, 0, 0, E, 0, 0, R, 0]

/-- Probability of catalytic exit in the undiluted removal reaction. -/
def β (k : Fin 11 → ℝ) := k 10 / (k 9 + k 10)

/-- Probability of dissociation in the undiluted ATP branch. -/
def τ (k : Fin 11 → ℝ) := k 3 / (k 3 + k 4)

/-- Positive weighted amount of the six species absent at the corner. -/
def W (k : Fin 11 → ℝ) (x : Fin 8 → ℝ) :=
  (1 + ratio k) * x 0 + x 1 + τ k * x 2 + x 5 + (1 + ratio k + β k) * x 7 + x 4

variable {k : Fin 11 → ℝ} {E R m : ℝ}

theorem coeff (hk : ∀ i, 0 < k i) :
    0 < ratio k ∧ 0 < τ k ∧ 0 < β k ∧ 0 < k 8 * β k := by
  have h := div_pos (hk 10) (add_pos (hk 9) (hk 10))
  exact ⟨div_pos (mul_pos (hk 2) (hk 4)) (mul_pos (hk 1) (add_pos (hk 3) (hk 4))),
    div_pos (hk 3) (add_pos (hk 3) (hk 4)),h,mul_pos (hk 8) h⟩

theorem continuous_W (k : Fin 11 → ℝ) : Continuous (W k) := by unfold W; fun_prop

theorem W_deriv (y : ℝ → Fin 8 → ℝ) (v : Fin 8 → ℝ) (t : ℝ)
    (hd : ∀ i, HasDerivAt (fun s => y s i) (v i) t) :
    HasDerivAt (fun s => W k (y s)) (W k v) t :=
  ((((((hd 0).const_mul (1 + ratio k)).add (hd 1)).add ((hd 2).const_mul (τ k))).add
    (hd 5)).add ((hd 7).const_mul (1 + ratio k + β k))).add (hd 4)

/-- Exact drift, including balanced replacement off the conserved class. -/
theorem drift (hk : ∀ i, 0 < k i) (x : Fin 8 → ℝ) :
    W k (velocity k m E R x) =
      k 8 * β k * x 0 * (x 6 - Growth.Y k) + m * (E + R - W k x) := by
  have h₁ := hk 1
  have h₂ := hk 2
  have h₃ := hk 3
  have h₄ := hk 4
  have h₈ := hk 8
  have h₉ := hk 9
  have h₁₀ := hk 10
  have ha : k 1 * ratio k = k 2 * (1 - τ k) := by
    unfold ratio τ
    field_simp
    ring
  have hb : (k 9 + k 10) * β k = k 10 := mul_div_cancel₀ _ (add_pos h₉ h₁₀).ne'
  have ht : (k 3 + k 4) * τ k = k 3 := mul_div_cancel₀ _ (add_pos h₃ h₄).ne'
  have hs : k 8 * β k * Growth.Y k = k 0 * ratio k := by
    unfold β Growth.Y envzACRValue ratio
    field_simp
  norm_num [W,velocity,envz_field]
  linear_combination x 1 * ha - x 7 * hb - x 2 * ht + x 0 * hs

theorem lower (hk : ∀ i, 0 < k i) (x : Fin 8 → ℝ) (hn : ∀ i, 0 ≤ x i) :
    0 ≤ W k x ∧ x 0 + x 1 + τ k * x 2 + x 4 + x 5 + x 7 ≤ W k x := by
  obtain ⟨ha,ht,hb,_⟩ := coeff hk
  unfold W
  constructor <;> linarith only [hn 0,hn 1,hn 4,hn 5,hn 7,mul_nonneg ha.le (hn 0),
    mul_nonneg ha.le (hn 7),mul_nonneg hb.le (hn 7),mul_nonneg ht.le (hn 2)]

theorem W_zero (hk : ∀ i, 0 < k i) (x : Fin 8 → ℝ) (hn : ∀ i, 0 ≤ x i)
    (ht : envzCons x = ![E, R]) (hw : W k x = 0) : x = corner E R := by
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun ht 0
  have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun ht 1
  have ht' := (coeff hk).2.1
  have h := (lower hk x hn).2
  have h₂ : x 2 = 0 := by
    apply le_antisymm _ (hn 2)
    apply le_of_mul_le_mul_left _ ht'
    linarith [hn 0,hn 1,hn 4,hn 5,hn 7]
  rw [h₂,mul_zero] at h
  funext i
  fin_cases i <;> norm_num [corner] <;> linarith [hn 0,hn 1,hn 4,hn 5,hn 7]


/-- Linear correction that detects precursor pools before they reach ADP-bound EnvZ. -/
def F (u v l : ℝ) (x : Fin 8 → ℝ) := u * x 0 + v * x 1 + l * x 5

theorem precursor (hk : ∀ i, 0 < k i) (hE : 0 < E) {H : ℝ} (hH : 0 < H) :
    ∃ u v l C : ℝ, 0 < u ∧ 0 < v ∧ 0 < l ∧ 0 < C ∧
      ∀ (x : Fin 8 → ℝ) (R m : ℝ), (∀ i, 0 ≤ x i) → envzCons x = ![E, R] →
        R ≤ H → 0 ≤ m →
        W k x - C * x 0 - m * F u v l x ≤ F u v l (velocity k m E R x) := by
  obtain ⟨ha,ht,hb,_⟩ := coeff hk
  have hB := hk 1
  have hD := hk 3
  have hJ := hk 7
  have hK := add_pos (hk 9) (hk 10)
  have hb' := hk 5
  have hI := hk 6
  have hC := hk 2
  have hA := hk 0
  have hk' := hk 8
  let q := H / E
  let l := 1 / (k 5 * E)
  let v := (1 + q + l * (k 6 + k 7)) / k 7 + (τ k + q) / k 3
  let u := (1 + q + v * (k 1 + k 2)) / k 1 + (1 + ratio k + β k + q) / (k 9 + k 10)
  have hq : 0 < q := by unfold q; positivity
  have hl : 0 < l := by unfold l; positivity
  have hv : 0 < v := by unfold v; positivity
  have hu : 0 < u := by unfold u; positivity
  refine ⟨u,v,l,1 + ratio k + q + u * (k 0 + k 8 * H),hu,hv,hl,by positivity,?_⟩
  intro x R m hn hx hr hm
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun hx 0
  have hy : x 4 + x 5 + x 6 + x 7 = R := congrFun hx 1
  have hr' : x 4 ≤ q * (x 0 + x 1 + x 2 + x 5 + x 7) + l * k 5 * x 3 * x 4 := by
    have h₁ : E * q = H := mul_div_cancel₀ _ hE.ne'
    have h₂ : E * l * k 5 = 1 := by unfold l; field_simp
    apply le_of_mul_le_mul_left _ hE
    have hh := mul_le_mul_of_nonneg_right (show x 4 ≤ H by linarith [hn 5,hn 6,hn 7])
      (show 0 ≤ x 0 + x 1 + x 2 + x 5 + x 7 by linarith [hn 0,hn 1,hn 2,hn 5,hn 7])
    linear_combination hh - x 4 * he - (x 0 + x 1 + x 2 + x 5 + x 7) * h₁ - x 3 * x 4 * h₂
  have hj : 1 + q + l * (k 6 + k 7) ≤ v * k 7 := by
    rw [← div_le_iff₀ hJ]; unfold v; exact le_add_of_nonneg_right (by positivity)
  have hd : τ k + q ≤ v * k 3 := by
    rw [← div_le_iff₀ hD]; unfold v; exact le_add_of_nonneg_left (by positivity)
  have hz : 1 + q + v * (k 1 + k 2) ≤ u * k 1 := by
    rw [← div_le_iff₀ hB]; unfold u; exact le_add_of_nonneg_right (by positivity)
  have hh : 1 + ratio k + β k + q ≤ u * (k 9 + k 10) := by
    rw [← div_le_iff₀ hK]; unfold u; exact le_add_of_nonneg_left (by positivity)
  have hs := mul_le_mul_of_nonneg_left (show x 6 ≤ H by linarith [hn 4,hn 5,hn 7])
    (mul_nonneg (mul_nonneg hu.le hk'.le) (hn 0))
  norm_num [F,velocity,envz_field,W]
  linarith only [hr',hs,mul_nonneg (mul_nonneg hv.le hA.le) (hn 0),
    mul_le_mul_of_nonneg_right hj (hn 5),
    mul_le_mul_of_nonneg_right hd (hn 2),mul_le_mul_of_nonneg_right hz (hn 1),
    mul_le_mul_of_nonneg_right hh (hn 7),mul_nonneg (mul_nonneg hv.le hm) hE.le]


/-- Bound the loss terms in the derivative of the product of the two ADP pools. -/
def loss (k : Fin 11 → ℝ) (E H : ℝ) :=
  k 8 * E + k 0 + k 8 * H + k 9 + k 10 + 2

theorem product (hk : ∀ i, 0 < k i) {L H : ℝ} (hr : L ≤ R) (hR : R ≤ H)
    (hm : m ≤ 1) (x : Fin 8 → ℝ) (hn : ∀ i, 0 ≤ x i) (hx : envzCons x = ![E, R]) :
    k 8 * L * x 0 ^ 2 - loss k E H * x 0 * (R - x 6) ≤
      velocity k m E R x 0 * x 7 + x 0 * velocity k m E R x 7 := by
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun hx 0
  have hy : x 4 + x 5 + x 6 + x 7 = R := congrFun hx 1
  have h : x 7 ≤ R - x 6 := by linarith [hn 4,hn 5]
  have h₀ := hn 0
  have h₇ := hn 7
  have hH : 0 ≤ H := by linarith [hn 6]
  have h₈ := hk 8
  have ha := hk 0
  have hn' := hk 9
  have ho := hk 10
  have h₁ := mul_le_mul_of_nonneg_left h
    (show 0 ≤ (k 0 + k 8 * H + k 9 + k 10 + 2) * x 0 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (show x 0 ≤ E by linarith [hn 1,hn 2,hn 3,hn 5])
    (mul_nonneg (mul_nonneg h₈.le h₀) (h₇.trans h))
  norm_num [velocity,envz_field,loss]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hr (mul_nonneg h₈.le (sq_nonneg (x 0))),
    mul_le_mul_of_nonneg_right (show x 6 ≤ H by linarith) (mul_nonneg (mul_nonneg h₈.le h₀) h₇),
    mul_le_mul_of_nonneg_right hm (mul_nonneg h₀ h₇),
    mul_nonneg (mul_nonneg (hk 1).le (hn 1)) h₇,
    mul_nonneg (add_nonneg hn'.le ho.le) (sq_nonneg (x 7))]

private theorem combine {a w f A B D d g C ε η P δ : ℝ}
    (ha : 0 ≤ a) (haw : a ≤ w) (hf : 0 ≤ f) (hm : 0 ≤ m)
    (hd : 0 < d) (hg : 0 < g) (he : 0 < ε) (hi : 0 < η)
    (hP : 0 ≤ P) (hs : 0 ≤ R) (hδ : 0 ≤ δ)
    (hf' : η * f ≤ 1 / 4) (he' : ε * E ≤ d / 4) (hi' : η * C ^ 2 ≤ ε * g)
    (hA : A ≤ d * w * δ - d * a * R + m * (P - w))
    (hB : g * a ^ 2 - E * a * R ≤ B) (hD : w - C * a - m * f ≤ D) :
    A - ε * B - η * (A * f + w * D) ≤ d * w * δ + m * P - η/2 * w^2 := by
  have hw := ha.trans haw
  have h₁ := mul_le_mul_of_nonneg_left hA (show 0 ≤ 1 - η*f by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hf' (show 0 ≤ d*a*R + 2*m*w by positivity)
  have h₃ := mul_le_mul_of_nonneg_right he' (mul_nonneg ha hs)
  have h₄ := mul_le_mul_of_nonneg_right hi' (sq_nonneg a)
  linarith only [h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_left hB he.le,
    mul_le_mul_of_nonneg_left hD (mul_nonneg hi.le hw),
    mul_nonneg hi.le (sq_nonneg (w-C*a)), show 0 ≤ ε*g*a^2 by positivity,
    show 0 ≤ d*a*R by positivity, show 0 ≤ m*w by positivity,
    show 0 ≤ η*f*(d*w*δ + m*P) by positivity]


/-- Strict Lyapunov estimate with uniform constants on a positive abundance interval. -/
structure Estimate (k : Fin 11 → ℝ) (E L H : ℝ) where
  V : (Fin 8 → ℝ) → ℝ
  cont : Continuous V
  rate : ℝ
  pos : 0 < rate
  bounds : ∀ (x : Fin 8 → ℝ) (R : ℝ), (∀ i, 0 ≤ x i) → envzCons x = ![E, R] →
    L ≤ R → R ≤ H → W k x / 2 ≤ V x ∧ V x ≤ W k x
  decay : ∀ (y : ℝ → Fin 8 → ℝ) (t R m : ℝ), (∀ i, 0 ≤ y t i) →
    envzCons (y t) = ![E, R] → L ≤ R → R ≤ H → 0 ≤ m → m ≤ 1 →
    HasDerivAt y (velocity k m E R (y t)) t →
    ∃ b, HasDerivAt (fun s => V (y s)) b t ∧
      b ≤ k 8 * β k * W k (y t) * max (R - Growth.Y k) 0 + m * (E + R) - rate * W k (y t)^2

theorem estimate (hk : ∀ i, 0 < k i) (hE : 0 < E) {L H : ℝ} (hL : 0 < L) (hH : 0 < H) :
    Nonempty (Estimate k E L H) := by
  obtain ⟨u,v,l,C,hu,hv,hl,hC,hF⟩ := precursor hk hE hH
  obtain ⟨_,_,_,hd⟩ := coeff hk
  let K := Icc (0 : Fin 8 → ℝ) (fun _ => E + H)
  obtain ⟨M,hM⟩ := (show IsCompact K from isCompact_Icc).exists_bound_of_continuousOn
    ((continuous_W k).add (show Continuous (F u v l) by unfold F; fun_prop)).continuousOn
  have h₈ := hk 8
  have h₀ := hk 0
  have h₉ := hk 9
  have h₁₀ := hk 10
  have hp : 0 < loss k E H := by unfold loss; positivity
  let ε := min ((1/4) / (|M|+1)) ((k 8 * β k / 4) / loss k E H)
  have he : 0 < ε := lt_min (by positivity) (div_pos (by positivity) hp)
  let η := min ((1/4) / (|M|+1)) (ε * (k 8 * L) / C^2)
  have hi : 0 < η := by unfold η; positivity
  have aux (x : Fin 8 → ℝ) (R : ℝ) (hn : ∀ i, 0 ≤ x i) (hx : envzCons x = ![E, R])
      (hr : R ≤ H) : 0 ≤ F u v l x ∧ η * F u v l x ≤ 1/4 ∧ ε * x 7 ≤ 1/4 ∧ x 0 ≤ W k x := by
    have heq : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun hx 0
    have hy : x 4 + x 5 + x 6 + x 7 = R := congrFun hx 1
    have hK : x ∈ K := by
      refine ⟨hn,?_⟩
      intro i
      change x i ≤ E + H
      fin_cases i <;> simp <;> linarith only
        [heq,hy,hr,hE,hH,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7]
    have hm : W k x + F u v l x ≤ |M| := by
      simpa [Real.norm_eq_abs] using (le_abs_self (W k x + F u v l x)).trans
        ((show |W k x + F u v l x| ≤ M by
          simpa [Real.norm_eq_abs] using hM x hK).trans (le_abs_self M))
    have hf : 0 ≤ F u v l x := by
      unfold F
      exact add_nonneg (add_nonneg (mul_nonneg hu.le (hn 0)) (mul_nonneg hv.le (hn 1)))
        (mul_nonneg hl.le (hn 5))
    have hw : x 0 + x 7 ≤ W k x := by
      linarith only [(lower hk x hn).2,hn 1,hn 4,hn 5,mul_nonneg (coeff hk).2.1.le (hn 2)]
    have h₁ : η * (|M|+1) ≤ 1/4 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
    have h₂ : ε * (|M|+1) ≤ 1/4 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
    exact ⟨hf,(mul_le_mul_of_nonneg_left (by linarith [hn 0,hn 7]) hi.le).trans h₁,
      (mul_le_mul_of_nonneg_left (by linarith [hn 0]) he.le).trans h₂,by linarith [hn 7]⟩
  refine ⟨⟨fun x => W k x - ε * (x 0 * x 7) - η * (W k x * F u v l x),
    by unfold W F; fun_prop,η/2,by positivity,?_,?_⟩⟩
  · intro x R hn hx _ hr
    obtain ⟨hf,h₁,h₂,h₃⟩ := aux x R hn hx hr
    have hw := (lower hk x hn).1
    constructor <;> linarith only [mul_le_mul_of_nonneg_right h₁ hw,
      mul_le_mul_of_nonneg_right h₂ (hn 0),h₃,mul_nonneg hi.le (mul_nonneg hw hf),
      mul_nonneg he.le (mul_nonneg (hn 0) (hn 7))]
  intro y t R m hn hx hr hR hm hm' hy
  have dy := hasDerivAt_pi.mp hy
  have dw := W_deriv (k := k) y _ t dy
  have df := (((dy 0).const_mul u).add ((dy 1).const_mul v)).add ((dy 5).const_mul l)
  refine ⟨_,(dw.sub (((dy 0).mul (dy 7)).const_mul ε)).sub ((dw.mul df).const_mul η),?_⟩
  obtain ⟨hf,h₁,_,h₃⟩ := aux (y t) R hn hx hR
  have hs : y t 4 + y t 5 + y t 6 + y t 7 = R := congrFun hx 1
  refine combine (R := R - y t 6) (hn 0) h₃ hf hm hd (mul_pos h₈ hL) he hi (by linarith)
    (by linarith [hn 4,hn 5,hn 7]) (le_max_right _ _) h₁
    ((le_div_iff₀ hp).mp (min_le_right _ _))
    ((le_div_iff₀ (pow_pos hC 2)).mp (min_le_right _ _)) ?_
    (product hk hr hR hm' _ hn hx) (hF _ R m hn hx hR hm)
  rw [drift hk]
  linarith only [mul_le_mul_of_nonneg_left (le_max_left (R - Growth.Y k) 0)
    (mul_nonneg hd.le (hn 0)),mul_le_mul_of_nonneg_right h₃
      (mul_nonneg hd.le (le_max_right (R - Growth.Y k) 0))]


private theorem upper_time (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c)
    (hn : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hd : ∀ t, 0 ≤ t → ∃ b, HasDerivAt f b t ∧ b ≤ -c * f t ^ 2)
    (t : ℝ) (ht : 0 ≤ t) : f t ≤ f 0 ∧ c * t * f t ≤ 1 := by
  choose! b hb h using hd
  have ha : AntitoneOn f (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := b) (convex_Ici 0)
      (fun x hx => (hb x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hb x (interior_subset hx)).hasDerivWithinAt)
    exact fun x hx => (h x (interior_subset hx)).trans
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _))
  refine ⟨ha (le_refl 0) ht ht,?_⟩
  rcases ht.eq_or_lt with rfl|ht
  · simp
  rcases (hn t ht.le).eq_or_lt with h₀|h₀
  · simp [← h₀]
  have hp (x) (hx : x ∈ Icc 0 t) := h₀.trans_le (ha hx.1 ht.le hx.2)
  have hi (x) (hx : x ∈ Icc 0 t) := (hb x hx.1).inv (hp x hx).ne'
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope _ _ ht
    (fun x hx => (hi x hx).continuousAt.continuousWithinAt)
    (fun x hx => hi x (Ioo_subset_Icc_self hx))
  have hh : c ≤ -b x / f x ^ 2 := (le_div_iff₀ (pow_pos (hp x (Ioo_subset_Icc_self hx)) 2)).mpr
    (by linarith [h x hx.1.le])
  rw [hx',sub_zero,le_div_iff₀ ht] at hh
  apply (le_div_iff₀ h₀).mp
  rw [one_div]
  exact hh.trans (sub_le_self _ (inv_nonneg.mpr (hn _ le_rfl)))

private theorem lower_time (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c)
    (hn : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hd : ∀ t, 0 ≤ t → ∃ b, HasDerivAt f b t ∧ -c * f t ^ 2 ≤ b)
    (t : ℝ) (ht : 0 ≤ t) : f 0 ≤ (1 + c * t * f 0) * f t := by
  choose! b hb h using hd
  rcases ht.eq_or_lt with rfl|ht
  · simp
  have aux (δ : ℝ) (hδ : 0 < δ) :
      f 0 + δ ≤ (1 + c * t * (f 0 + δ)) * (f t + δ) := by
    have hp (x) (hx : 0 ≤ x) := add_pos_of_nonneg_of_pos (hn x hx) hδ
    have hi (x) (hx : x ∈ Icc 0 t) := ((hb x hx.1).add_const δ).inv (hp x hx.1).ne'
    obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope _ _ ht
      (fun x hx => (hi x hx).continuousAt.continuousWithinAt)
      (fun x hx => hi x (Ioo_subset_Icc_self hx))
    have hh : -b x / (f x + δ)^2 ≤ c := by
      apply (div_le_iff₀ (pow_pos (hp x hx.1.le) 2)).mpr
      have hu := pow_le_pow_left₀ (hn x hx.1.le) (le_add_of_nonneg_right hδ.le) 2
      linarith only [h x hx.1.le,mul_le_mul_of_nonneg_left hu hc.le]
    rw [hx',sub_zero,div_le_iff₀ ht] at hh
    have h₁ := hp 0 le_rfl
    have h₂ := hp t ht.le
    change (f t + δ)⁻¹ - (f 0 + δ)⁻¹ ≤ c * t at hh
    field_simp at hh
    linarith
  have hu : f 0 + 0 ≤ (1 + c * t * (f 0 + 0)) * (f t + 0) :=
    le_of_tendsto_of_tendsto (f := fun δ => f 0 + δ)
      (g := fun δ => (1 + c * t * (f 0 + δ)) * (f t + δ))
      ((show Continuous (fun δ => f 0 + δ) by fun_prop).continuousWithinAt (s := Ioi 0) (x := 0))
      ((show Continuous (fun δ => (1 + c * t * (f 0 + δ)) * (f t + δ)) by
        fun_prop).continuousWithinAt)
      (eventually_mem_nhdsWithin.mono fun δ hδ => aux δ hδ)
  simpa using hu


theorem corner_distance (hk : ∀ i, 0 < k i) (x : Fin 8 → ℝ) (hn : ∀ i, 0 ≤ x i)
    (hx : envzCons x = ![E, R]) :
    dist x (corner E R) ≤ (1 + 1 / τ k) * W k x := by
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun hx 0
  have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun hx 1
  obtain ⟨hw,hw'⟩ := lower hk x hn
  have ht := (coeff hk).2.1
  have hu : x 2 ≤ W k x / τ k := by
    rw [le_div_iff₀ ht]
    linarith [hn 0,hn 1,hn 4,hn 5,hn 7]
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (by positivity),add_mul,one_mul,one_div,
    inv_mul_eq_div]
  intro i
  fin_cases i <;> norm_num [corner,Real.norm_eq_abs,abs_le] <;>
    constructor <;> linarith only [he,hr,hu,hw',hn 0,hn 1,hn 2,hn 4,hn 5,hn 7,
      mul_nonneg ht.le (hn 2)]

/-- Uniform relaxation on and below the threshold. At equality the weighted
deficit also satisfies a reciprocal lower bound for every noncorner start. -/
theorem critical_relaxation (hk : ∀ i, 0 < k i) (hE : 0 < E) (hR : 0 < R)
    (hs : R ≤ Growth.Y k) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ → Fin 8 → ℝ, envzCons (y 0) = ![E, R] →
      (∀ t, 0 ≤ t → HasDerivAt y (velocity k 0 E R (y t)) t) →
      (∀ t, 0 ≤ t → 0 ≤ y t) →
      Tendsto y atTop (𝓝 (corner E R)) ∧ ∀ t, 0 ≤ t →
        W k (y t) ≤ 2 * W k (y 0) ∧ c * t * W k (y t) ≤ 2 ∧
        (R = Growth.Y k → W k (y 0) ≤ (1 + k 8 * β k * t * W k (y 0)) * W k (y t)) := by
  obtain ⟨p⟩ := estimate hk hE hR hR
  refine ⟨p.rate,p.pos,?_⟩
  intro y h₀ hd hn
  have hx (t) (ht : 0 ≤ t) : envzCons (y t) = ![E, R] := by
    funext i
    rw [finite_totals k 0 E R y t ht (fun s h => hd s h.1),h₀]
    simp
  have hb (t) (ht : 0 ≤ t) := p.bounds _ R (hn t ht) (hx t ht) le_rfl le_rfl
  have hw (t) (ht : 0 ≤ t) := (lower hk (y t) (hn t ht)).1
  have hv (t) (ht : 0 ≤ t) : 0 ≤ p.V (y t) := (div_nonneg (hw t ht) zero_le_two).trans (hb t ht).1
  have hu := upper_time (fun t => p.V (y t)) p.pos hv (by
    intro t ht
    obtain ⟨b,db,bb⟩ := p.decay y t R 0 (hn t ht) (hx t ht) le_rfl le_rfl le_rfl
      zero_le_one (hd t ht)
    refine ⟨b,db,?_⟩
    rw [max_eq_right (sub_nonpos.mpr hs)] at bb
    linarith only [bb,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hv t ht) (hb t ht).2 2) p.pos.le])
  have bound (t) (ht : 0 ≤ t) : p.rate * t * W k (y t) ≤ 2 := by
    linarith only [(hu t ht).2,mul_le_mul_of_nonneg_left (hb t ht).1 (mul_nonneg p.pos.le ht)]
  constructor
  · have ht' := (coeff hk).2.1
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (g := fun t => ((1 + 1 / τ k) * 2 / p.rate) / t) ?_ (tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    apply (corner_distance hk _ (hn t ht.le) (hx t ht.le)).trans
    rw [le_div_iff₀ ht,le_div_iff₀ p.pos]
    linarith only [mul_le_mul_of_nonneg_left (bound t ht.le) (show 0 ≤ 1 + 1 / τ k by positivity)]
  intro t ht
  refine ⟨by linarith only [(hu t ht).1,(hb t ht).1,(hb 0 le_rfl).2],bound t ht,?_⟩
  intro heq
  have hd' := (coeff hk).2.2.2
  refine lower_time (fun s => W k (y s)) hd' hw ?_ t ht
  intro s hs'
  refine ⟨_,W_deriv y _ s (hasDerivAt_pi.mp (hd s hs')),?_⟩
  rw [drift hk,← heq]
  have hr : y s 4 + y s 5 + y s 6 + y s 7 = R := congrFun (hx s hs') 1
  have hn' : ∀ i, 0 ≤ y s i := hn s hs'
  have hh : y s 0 + (R - y s 6) ≤ W k (y s) := by
    linarith only [hr,(lower hk _ hn').2,hn' 1,mul_nonneg (coeff hk).2.1.le (hn' 2)]
  have hp : 0 ≤ R - y s 6 := by linarith only [hr,hn' 4,hn' 5,hn' 7]
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul
    (show y s 0 ≤ W k (y s) by linarith only [hp,hh])
    (show R - y s 6 ≤ W k (y s) by linarith only [hh,hn' 0]) hp (hw s hs')) hd'.le]

end LeanTheory.CRN.Design.Critical
