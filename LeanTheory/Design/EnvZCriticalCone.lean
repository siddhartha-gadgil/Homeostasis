/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZCritical

/-! # A quadratic cone at the critical EnvZ boundary -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical

open Phase Sensor Filter Set
open scoped Topology

abbrev State := Fin 8 → ℝ

variable {k : Fin 11 → ℝ} {E : ℝ}

/-- Exact secant of the mass action field, with the two bilinearities
expanded in the same direction. -/
def secantField (k : Fin 11 → ℝ) (x y d : State) : State :=
  let p := k 5 * (x 3 * d 4 + y 4 * d 3)
  let h := k 8 * (x 6 * d 0 + y 0 * d 6)
  ![-k 0 * d 0 + (k 9 + k 10) * d 7 + k 1 * d 1 - h,
    k 0 * d 0 - (k 1 + k 2) * d 1 + k 3 * d 2 + k 7 * d 5,
    k 2 * d 1 - (k 3 + k 4) * d 2,
    k 4 * d 2 - p + k 6 * d 5,
    k 10 * d 7 - p + k 6 * d 5,
    p - (k 6 + k 7) * d 5,
    k 9 * d 7 + k 7 * d 5 - h,
    h - (k 9 + k 10) * d 7]

theorem secant_eq (k : Fin 11 → ℝ) (m E R : ℝ) (x y : State) :
    velocity k m E R x - velocity k m E R y =
      secantField k x y (x-y) - m • (x-y) := by
  funext i
  fin_cases i <;> norm_num [secantField,velocity,envz_field] <;> ring

/-- Critical linearization. -/
def K (k : Fin 11 → ℝ) (E : ℝ) :=
  secantField k (corner E (Growth.Y k)) (corner E (Growth.Y k))

theorem conserved (hk : ∀ i, 0 < k i) (E : ℝ) (d : State) : W k (K k E d) = 0 := by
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
  norm_num [K,W,secantField,corner]
  linear_combination d 1 * ha - d 7 * hb - d 2 * ht + d 0 * hs

/-- Positive right null vector for the six active coordinates. The two
unused entries are set to one to allow componentwise division. -/
structure Profile (k : Fin 11 → ℝ) (E : ℝ) where
  v : State
  pos : ∀ i, 0 < v i
  bal : ∀ i, i ≠ 3 → i ≠ 6 → K k E v i = 0

theorem profile_exists (hk : ∀ i, 0 < k i) (hE : 0 < E) : Nonempty (Profile k E) := by
  have h₀ := hk 0
  have h₁ := hk 1
  have h₂ := hk 2
  have h₃ := hk 3
  have h₄ := hk 4
  have h₅ := hk 5
  have h₆ := hk 6
  have h₇ := hk 7
  have h₈ := hk 8
  have h₉ := hk 9
  have h₁₀ := hk 10
  have hs := Growth.Y_pos hk
  let z := k 0 / k 1
  let t := k 2 * z / (k 3 + k 4)
  let h := k 8 * Growth.Y k / (k 9 + k 10)
  let c := k 10 * h / k 7
  let r := (k 6 + k 7) * c / (k 5 * E)
  have hz : 0 < z := by unfold z; positivity
  have ht : 0 < t := by unfold t; positivity
  have hh : 0 < h := by unfold h; positivity
  have hc : 0 < c := by unfold c; positivity
  have hr : 0 < r := by unfold r; positivity
  refine ⟨⟨![1,z,t,1,r,c,1,h],?_,?_⟩⟩
  · intro i
    fin_cases i <;> norm_num <;> assumption
  have a : k 1 * z = k 0 := mul_div_cancel₀ _ h₁.ne'
  have b : (k 3 + k 4) * t = k 2 * z := mul_div_cancel₀ _ (add_pos h₃ h₄).ne'
  have d : (k 9 + k 10) * h = k 8 * Growth.Y k := mul_div_cancel₀ _ (add_pos h₉ h₁₀).ne'
  have e : k 7 * c = k 10 * h := mul_div_cancel₀ _ h₇.ne'
  have f : (k 5 * E) * r = (k 6 + k 7) * c := mul_div_cancel₀ _ (mul_pos h₅ hE).ne'
  have g : k 4 * t = k 10 * h := by
    unfold t z h Growth.Y envzACRValue
    field_simp
  intro i hi hj
  fin_cases i <;> first | contradiction |
    (norm_num [K,secantField,corner]; linarith only [a,b,d,e,f,g])


/-- Relative coordinate energy pairing. -/
def pair (v d e : State) (k : Fin 11 → ℝ) :=
  W k (fun i => d i / v i * e i)

private theorem edge_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℝ)
    (h : a * b * (x - y) ^ 2 ≤ 0) : x = y := by
  by_contra hh
  exact (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hh))).not_ge h

theorem rigid (hk : ∀ i, 0 < k i) (hE : 0 < E) (p : Profile k E)
    (d : State) (hd : 0 ≤ pair p.v d (K k E d) k) :
    ∃ c : ℝ, ∀ i, i ≠ 3 → i ≠ 6 → d i = c * p.v i := by
  let v := p.v
  have hp : ∀ i, 0 < v i := p.pos
  let x : Fin 8 → ℝ := fun i => d i / v i
  have hx : d = fun i => v i * x i := by
    funext i
    exact (mul_div_cancel₀ _ (hp i).ne').symm
  change 0 ≤ W k (fun i => x i * K k E d i) at hd
  rw [hx] at hd
  have hc := conserved hk E (fun i => v i * (x i)^2)
  have hv : W k (fun i => (x i)^2 * K k E v i) = 0 := by
    simp [W,v,p.bal 0 (by norm_num) (by norm_num),
      p.bal 1 (by norm_num) (by norm_num),
      p.bal 2 (by norm_num) (by norm_num),
      p.bal 4 (by norm_num) (by norm_num),
      p.bal 5 (by norm_num) (by norm_num),
      p.bal 7 (by norm_num) (by norm_num)]
  have he :
      (1 + ratio k) * k 1 * v 1 * (x 0 - x 1) ^ 2 +
      (1 + ratio k) * (k 9 + k 10) * v 7 * (x 0 - x 7) ^ 2 +
      1 * k 0 * v 0 * (x 1 - x 0) ^ 2 +
      1 * k 3 * v 2 * (x 1 - x 2) ^ 2 +
      1 * k 7 * v 5 * (x 1 - x 5) ^ 2 +
      τ k * k 2 * v 1 * (x 2 - x 1) ^ 2 +
      1 * k 10 * v 7 * (x 4 - x 7) ^ 2 +
      1 * k 6 * v 5 * (x 4 - x 5) ^ 2 +
      1 * (k 5 * E) * v 4 * (x 5 - x 4) ^ 2 +
      (1 + ratio k + β k) * (k 8 * Growth.Y k) * v 0 * (x 7 - x 0) ^ 2 ≤ 0 := by
    norm_num [W,K,secantField,corner] at hc hd hv
    linear_combination hc + 2 * hd + hv
  obtain ⟨ha,ht,hb,_⟩ := coeff hk
  have h₀ : 0 < 1 + ratio k := by positivity
  have h₇ : 0 < 1 + ratio k + β k := by positivity
  have b01 : 0 < (1 + ratio k) * k 1 := mul_pos h₀ (hk 1)
  have n01 := mul_nonneg (mul_pos b01 (hp 1)).le (sq_nonneg (x 0 - x 1))
  have b07 : 0 < (1 + ratio k) * (k 9 + k 10) := mul_pos h₀ (add_pos (hk 9) (hk 10))
  have n07 := mul_nonneg (mul_pos b07 (hp 7)).le (sq_nonneg (x 0 - x 7))
  have b10 : 0 < 1 * k 0 := mul_pos one_pos (hk 0)
  have n10 := mul_nonneg (mul_pos b10 (hp 0)).le (sq_nonneg (x 1 - x 0))
  have b12 : 0 < 1 * k 3 := mul_pos one_pos (hk 3)
  have n12 := mul_nonneg (mul_pos b12 (hp 2)).le (sq_nonneg (x 1 - x 2))
  have b15 : 0 < 1 * k 7 := mul_pos one_pos (hk 7)
  have n15 := mul_nonneg (mul_pos b15 (hp 5)).le (sq_nonneg (x 1 - x 5))
  have b21 : 0 < τ k * k 2 := mul_pos ht (hk 2)
  have n21 := mul_nonneg (mul_pos b21 (hp 1)).le (sq_nonneg (x 2 - x 1))
  have b47 : 0 < 1 * k 10 := mul_pos one_pos (hk 10)
  have n47 := mul_nonneg (mul_pos b47 (hp 7)).le (sq_nonneg (x 4 - x 7))
  have b45 : 0 < 1 * k 6 := mul_pos one_pos (hk 6)
  have n45 := mul_nonneg (mul_pos b45 (hp 5)).le (sq_nonneg (x 4 - x 5))
  have b54 : 0 < 1 * (k 5 * E) := mul_pos one_pos (mul_pos (hk 5) hE)
  have n54 := mul_nonneg (mul_pos b54 (hp 4)).le (sq_nonneg (x 5 - x 4))
  have b70 : 0 < (1 + ratio k + β k) * (k 8 * Growth.Y k) :=
    mul_pos h₇ (mul_pos (hk 8) (Growth.Y_pos hk))
  have n70 := mul_nonneg (mul_pos b70 (hp 0)).le (sq_nonneg (x 7 - x 0))
  have e01 := edge_zero b01 (show 0 < v 1 from p.pos 1) (x 0) (x 1) (by
    linarith only [he,n01,n07,n10,n12,n15,n21,n47,n45,n54,n70])
  have e07 := edge_zero b07 (show 0 < v 7 from p.pos 7) (x 0) (x 7) (by
    linarith only [he,n01,n07,n10,n12,n15,n21,n47,n45,n54,n70])
  have e12 := edge_zero b12 (show 0 < v 2 from p.pos 2) (x 1) (x 2) (by
    linarith only [he,n01,n07,n10,n12,n15,n21,n47,n45,n54,n70])
  have e15 := edge_zero b15 (show 0 < v 5 from p.pos 5) (x 1) (x 5) (by
    linarith only [he,n01,n07,n10,n12,n15,n21,n47,n45,n54,n70])
  have e54 := edge_zero b54 (show 0 < v 4 from p.pos 4) (x 5) (x 4) (by
    linarith only [he,n01,n07,n10,n12,n15,n21,n47,n45,n54,n70])
  refine ⟨x 0,?_⟩
  intro i hi hj
  have h : x i = x 0 := by
    fin_cases i
    · rfl
    · exact e01.symm
    · exact (e01.trans e12).symm
    · contradiction
    · exact ((e01.trans e15).trans e54).symm
    · exact (e01.trans e15).symm
    · contradiction
    · exact e07.symm
  rw [hx]
  exact (show v i * x i = x 0 * v i by rw [h,mul_comm])


namespace Profile

variable (p : Profile k E)

/-- Symmetric form measuring displacement transverse to the slow direction.
Increasing the parameter opens a cone around that direction. -/
def B (δ : ℝ) (d e : State) :=
  W k p.v * pair p.v d e k - (1 + δ) * W k d * W k e

theorem weight (hk : ∀ i, 0 < k i) : 0 < W k p.v := by
  obtain ⟨ha,ht,hb,_⟩ := coeff hk
  have hp := p.pos
  unfold W
  exact add_pos (add_pos (add_pos (add_pos (add_pos
    (mul_pos (by positivity) (hp 0)) (hp 1)) (mul_pos ht (hp 2))) (hp 5))
    (mul_pos (by positivity) (hp 7))) (hp 4)

theorem variance (hk : ∀ i, 0 < k i) (d : State) (hd : p.B 0 d d ≤ 0) :
    ∃ c : ℝ, ∀ i, i ≠ 3 → i ≠ 6 → d i = c * p.v i := by
  have hp := p.pos
  have hw := p.weight hk
  let c := W k d / W k p.v
  let z := fun i => (d i - c * p.v i)^2 / p.v i
  have hn (i) : 0 ≤ z i := div_nonneg (sq_nonneg _) (hp i).le
  have eq (i) : z i = d i / p.v i * d i - 2 * c * d i + c^2 * p.v i := by
    unfold z
    have h := hp i
    field_simp
    ring
  have hh : W k z = pair p.v d d k - 2 * c * W k d + c^2 * W k p.v := by
    unfold pair W
    simp only [eq]
    ring
  have hz : W k z ≤ 0 := by
    apply le_of_mul_le_mul_left _ hw
    rw [hh,mul_zero]
    have he : c * W k p.v = W k d := div_mul_cancel₀ _ hw.ne'
    unfold B at hd
    linear_combination hd + (c * W k p.v - W k d) * he
  have hl := (lower hk z hn).2
  have h₂ := mul_nonneg (coeff hk).2.1.le (hn 2)
  have ht : τ k * z 2 ≤ 0 := by linarith only [hl,hz,hn 0,hn 1,hn 4,hn 5,hn 7]
  have ht' : z 2 ≤ 0 := nonpos_of_mul_nonpos_right ht (coeff hk).2.1
  refine ⟨c,?_⟩
  intro i hi hj
  have h : z i ≤ 0 := by
    fin_cases i <;> first | contradiction |
      (simp;
        linarith only [hl,hz,h₂,ht',hn 0,hn 1,hn 4,hn 5,hn 7])
  by_contra he
  exact (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr he)) (hp i)).not_ge h

theorem axis (hk : ∀ i, 0 < k i) (d : State) (hn : d ≠ 0) (ht : envzCons d = 0)
    (c : ℝ) (hc : ∀ i, i ≠ 3 → i ≠ 6 → d i = c * p.v i) :
    0 < d 0 * W k d ∧ d 6 * W k d < 0 ∧ ∀ δ : ℝ, 0 < δ → p.B δ d d < 0 := by
  have he : d 0 + d 1 + d 2 + d 3 + d 5 + d 7 = 0 := congrFun ht 0
  have hr : d 4 + d 5 + d 6 + d 7 = 0 := congrFun ht 1
  have h0 := hc 0 (by norm_num) (by norm_num)
  have h1 := hc 1 (by norm_num) (by norm_num)
  have h2 := hc 2 (by norm_num) (by norm_num)
  have h4 := hc 4 (by norm_num) (by norm_num)
  have h5 := hc 5 (by norm_num) (by norm_num)
  have h7 := hc 7 (by norm_num) (by norm_num)
  have hn' : c ≠ 0 := by
    intro h
    apply hn
    simp only [h,zero_mul] at h0 h1 h2 h4 h5 h7
    funext i
    fin_cases i <;> norm_num <;> linarith only [he,hr,h0,h1,h2,h4,h5,h7]
  have hw : W k d = c * W k p.v := by
    unfold W
    rw [h0,h1,h2,h4,h5,h7]
    ring
  have h6 : d 6 = -c * (p.v 4 + p.v 5 + p.v 7) := by linarith only [hr,h4,h5,h7]
  have hp := p.weight hk
  have hq := sq_pos_of_ne_zero hn'
  refine ⟨?_,?_,?_⟩
  · rw [h0,hw]
    linarith only [mul_pos (mul_pos hq (p.pos 0)) hp]
  · rw [h6,hw]
    linarith only [mul_pos (mul_pos hq (add_pos (add_pos (p.pos 4) (p.pos 5)) (p.pos 7))) hp]
  intro δ hδ
  have heq : pair p.v d d k = c^2 * W k p.v := by
    unfold pair W
    simp only [h0,h1,h2,h4,h5,h7,mul_div_cancel_right₀ _ (p.pos _).ne']
    ring
  unfold B
  rw [heq,hw]
  linarith only [mul_pos (mul_pos hδ hq) (sq_pos_of_ne_zero hp.ne')]


private theorem tube {X : Type} [MetricSpace X] (a : X) (P : X → State → Prop)
    (ho : IsOpen {z : X × State | P z.1 z.2})
    (h : ∀ d : State, d ≠ 0 → envzCons d = 0 → P a d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, dist x a < ε → ∀ d : State, ‖d‖ = 1 → envzCons d = 0 → P x d := by
  have hc : IsCompact {d : State | ‖d‖ = 1 ∧ envzCons d = 0} := by
    have he : {d : State | ‖d‖ = 1 ∧ envzCons d = 0} =
        Metric.sphere (0 : State) 1 ∩ {d | envzCons d = 0} := by ext; simp
    rw [he]
    exact (isCompact_sphere _ _).inter_right
      (isClosed_eq envzCons.continuous_of_finiteDimensional continuous_const)
  obtain ⟨U,V,hU,_,ha,hv,hu⟩ := generalized_tube_lemma (isCompact_singleton (x := a)) hc ho
    (by
      rintro ⟨x,d⟩ ⟨hx,hd,ht⟩
      change x = a at hx
      subst x
      exact h d (by intro he; simp [he] at hd) ht)
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (ha (mem_singleton a)))
  exact ⟨ε,hε,fun x hx d hd ht => hu (a := (x,d)) ⟨he hx,hv ⟨hd,ht⟩⟩⟩

theorem open_axis (hk : ∀ i, 0 < k i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : State, ‖d‖ = 1 → envzCons d = 0 → p.B δ d d ≤ 0 →
      0 < d 0 * W k d ∧ d 6 * W k d < 0 := by
  let P := fun (δ : ℝ) (d : State) =>
    0 < p.B δ d d ∨ (0 < d 0 * W k d ∧ d 6 * W k d < 0)
  have ho : IsOpen {z : ℝ × State | P z.1 z.2} := by
    unfold P B pair W
    rw [ofPred_or,ofPred_and]
    exact (isOpen_lt continuous_const (by fun_prop)).union
      ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const))
  obtain ⟨ε,hε,he⟩ := tube 0 P ho (by
    intro d hn ht
    rcases lt_or_ge 0 (p.B 0 d d) with h|h
    · exact Or.inl h
    obtain ⟨c,hc⟩ := p.variance hk d h
    have a := p.axis hk d hn ht c hc
    exact Or.inr ⟨a.1,a.2.1⟩)
  refine ⟨ε / 2,half_pos hε,fun d hd ht h => (he _ ?_ d hd ht).resolve_left h.not_gt⟩
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos (half_pos hε)]
  exact half_lt_self hε

theorem repel (hk : ∀ i, 0 < k i) (hE : 0 < E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y : State, dist x (corner E (Growth.Y k)) < ε →
      dist y (corner E (Growth.Y k)) < ε → ∀ d : State, ‖d‖ = 1 → envzCons d = 0 →
      0 ≤ p.B δ d d → p.B δ d (secantField k x y d) < 0 := by
  let P := fun (z : State × State) (d : State) =>
    p.B δ d d < 0 ∨ p.B δ d (secantField k z.1 z.2 d) < 0
  have ho : IsOpen {z : (State × State) × State | P z.1 z.2} := by
    unfold P B pair W
    rw [ofPred_or]
    apply IsOpen.union (isOpen_lt (by fun_prop) continuous_const)
    apply isOpen_lt _ continuous_const
    norm_num [secantField]
    fun_prop
  let a := corner E (Growth.Y k)
  obtain ⟨ε,hε,he⟩ := tube (a,a) P ho (by
    intro d hn ht
    rcases lt_or_ge (pair p.v d (K k E d) k) 0 with h|h
    · right
      change p.B δ d (K k E d) < 0
      rw [B,conserved hk,mul_zero,sub_zero]
      exact mul_neg_of_pos_of_neg (p.weight hk) h
    obtain ⟨c,hc⟩ := rigid hk hE p d h
    exact Or.inl ((p.axis hk d hn ht c hc).2.2 δ hδ))
  exact ⟨ε,hε,fun x y hx hy d hd ht h =>
    (he (x,y) (max_lt hx hy) d hd ht).resolve_left h.not_gt⟩


theorem scale (δ a : ℝ) (d e : State) :
    p.B δ (a • d) (a • e) = a ^ 2 * p.B δ d e := by
  have hw (x : State) : W k (a • x) = a * W k x := by simp [W]; ring
  have hp : pair p.v (a • d) (a • e) k = a ^ 2 * pair p.v d e k := by
    simp [pair,W,div_eq_mul_inv]
    ring
  rw [B,B,hp,hw,hw]
  ring

theorem diff (δ m : ℝ) (d e : State) :
    p.B δ d (e - m • d) = p.B δ d e - m * p.B δ d d := by
  have hw : W k (e - m • d) = W k e - m * W k d := by simp [W]; ring
  have hp : pair p.v d (e - m • d) k = pair p.v d e k - m * pair p.v d d k := by
    simp [pair,W]
    ring
  rw [B,B,B,hp,hw]
  ring

theorem derivative (δ : ℝ) (g : ℝ → State) (v : State) (t : ℝ) (hd : HasDerivAt g v t) :
    HasDerivAt (fun s => p.B δ (g s) (g s)) (2 * p.B δ (g t) v) t := by
  have hg := hasDerivAt_pi.mp hd
  have hw := W_deriv (k := k) g v t hg
  have hq := W_deriv (k := k) (fun s i => g s i / p.v i * g s i)
    (fun i => 2 * (g t i / p.v i * v i)) t (by
      intro i
      convert ((hg i).div_const (p.v i)).mul (hg i) using 1
      ring)
  have he : W k (fun i => 2 * (g t i / p.v i * v i)) = 2 * pair p.v (g t) v k := by
    unfold pair W
    ring
  rw [he] at hq
  convert (hq.const_mul (W k p.v)).sub ((hw.const_mul (1+δ)).mul hw) using 1
  · rfl
  unfold B
  ring

end Profile

/-- Complete orbits inside a common set with prescribed totals. -/
structure Core (k : Fin 11 → ℝ) (m E R : ℝ) (S : Set State) : Prop where
  compact : IsCompact S
  totals : ∀ x ∈ S, envzCons x = ![E, R]
  nonneg : ∀ x ∈ S, ∀ i, 0 ≤ x i
  lift : ∀ x ∈ S, ∃ g : ℝ → State, g 0 = x ∧ (∀ t, g t ∈ S) ∧
    ∀ t, HasDerivAt g (velocity k m E R (g t)) t

theorem normalize (d : State) (hn : d ≠ 0) (ht : envzCons d = 0) :
    ∃ a : ℝ, 0 < a ∧ ‖a • d‖ = 1 ∧ envzCons (a • d) = 0 := by
  refine ⟨‖d‖⁻¹,inv_pos.mpr (norm_pos_iff.mpr hn),?_,by rw [map_smul,ht,smul_zero]⟩
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

theorem alignment (hk : ∀ i, 0 < k i) (hE : 0 < E) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ m R : ℝ, 0 ≤ m → ∀ S : Set State, Core k m E R S →
      (∀ x ∈ S, dist x (corner E (Growth.Y k)) < ε) →
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → W k y ≤ W k x → y 0 < x 0 ∧ x 6 < y 6 := by
  obtain ⟨p⟩ := profile_exists hk hE
  obtain ⟨δ,hδ,ha⟩ := p.open_axis hk
  obtain ⟨ε,hε,hr⟩ := p.repel hk hE hδ
  refine ⟨ε,hε,?_⟩
  intro m R hm S hS hnear x hx y hy hne hw
  let f := fun z : State × State => p.B δ (z.1-z.2) (z.1-z.2)
  have hf : Continuous f := by unfold f Profile.B pair W; fun_prop
  have norm (u v : State) (hu : u ∈ S) (hv : v ∈ S) (h : u ≠ v) :=
    normalize (u-v) (sub_ne_zero.mpr h) (by rw [map_sub,hS.totals _ hu,hS.totals _ hv,sub_self])
  have hxy : p.B δ (x-y) (x-y) ≤ 0 := by
    by_contra! h
    obtain ⟨⟨u,v⟩,⟨hu,hv⟩,hmax⟩ := (hS.compact.prod hS.compact).exists_isMaxOn
      ⟨(x,y),hx,hy⟩ hf.continuousOn
    have hb : 0 < p.B δ (u-v) (u-v) := h.trans_le (hmax (a := (x,y)) ⟨hx,hy⟩)
    have hn : u ≠ v := by
      rintro rfl
      simp [Profile.B,pair,W] at hb
    obtain ⟨a,ha',hd,ht⟩ := norm u v hu hv hn
    have hs := hr u v (hnear u hu) (hnear v hv) _ hd ht
      (by rw [p.scale]; exact mul_nonneg (sq_nonneg _) hb.le)
    have he : secantField k u v (a • (u-v)) = a • secantField k u v (u-v) := by
      funext i
      fin_cases i <;> norm_num [secantField] <;> ring
    rw [he,p.scale] at hs
    obtain ⟨g,hg,hg',dg⟩ := hS.lift u hu
    obtain ⟨l,hl,hl',dl⟩ := hS.lift v hv
    have hlocal : IsLocalMax (fun t => f (g t,l t)) 0 := by
      apply Eventually.of_forall
      intro t
      change f (g t,l t) ≤ f (g 0,l 0)
      rw [hg,hl]
      exact hmax ⟨hg' t,hl' t⟩
    have heq := hlocal.hasDerivAt_eq_zero (p.derivative δ _ _ _ ((dg 0).sub (dl 0)))
    rw [hg,hl,secant_eq,p.diff] at heq
    have hlt := neg_of_mul_neg_right hs (sq_nonneg a)
    linarith only [heq,hlt,mul_nonneg hm hb.le]
  obtain ⟨a,ha',hd,ht⟩ := norm x y hx hy hne
  obtain ⟨h₀,h₆⟩ := ha _ hd ht (by
    rw [p.scale]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hxy)
  have he : W k (a • (x-y)) = a * (W k x - W k y) := by simp [W]; ring
  have hp : 0 ≤ W k (a • (x-y)) := he.symm ▸ mul_nonneg ha'.le (sub_nonneg.mpr hw)
  have hu := pos_of_mul_pos_left h₀ hp
  have hv := neg_of_mul_neg_left h₆ hp
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply] at hu hv
  exact ⟨sub_pos.mp (pos_of_mul_pos_right hu ha'.le),
    sub_neg.mp (neg_of_mul_neg_right hv ha'.le)⟩

end LeanTheory.CRN.Design.Critical
