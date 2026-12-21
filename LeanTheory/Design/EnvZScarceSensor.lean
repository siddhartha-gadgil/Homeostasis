/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZCutProjection

/-! # Explicit sensor scarcity tests uniform in regulator abundance and growth -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Cut

open Phase Sensor Filter Set
open scoped Topology

variable {k : Fin 11 → ℝ} {m E R Y q c : ℝ} {S : Set State}

/-- Largest sensor weight in the balance law. -/
def factor (k : Fin 11 → ℝ) := 1 + ratio k + β k

theorem factor_pos (hk : ∀ i, 0 < k i) : 0 < factor k := by
  obtain ⟨ha,_,hb,_⟩ := coeff hk
  unfold factor
  positivity

/-- The total amount outside the free acceptor pool is bounded independently
of the total amount of regulator, even along a whole recurrent set. -/
theorem acceptor (hk : ∀ i, 0 < k i) (hE : 0 < E) (hm : 0 ≤ m)
    (hS : Core k m E R S) (hb : m = 0 → ∀ z ∈ S, 0 < W k z)
    (x : State) (hx : x ∈ S) :
    R - (Growth.Y k + factor k * E) ≤ x 4 ∧ x 6 ≤ Growth.Y k + factor k * E := by
  obtain ⟨z,hz,hmin⟩ := hS.compact.exists_isMinOn ⟨x,hx⟩ (continuous_W k).continuousOn
  obtain ⟨g,hg,hcl,dg⟩ := hS.lift z hz
  have der := W_deriv (k := k) g _ 0 (hasDerivAt_pi.mp (dg 0))
  rw [hg,drift hk] at der
  have hloc : IsLocalMin (fun t => W k (g t)) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hg]
    exact hmin (hcl t)
  have he := hloc.hasDerivAt_eq_zero der
  obtain ⟨ha,ht,hβ,hd⟩ := coeff hk
  have hs := Growth.Y_pos hk
  have hn := hS.nonneg z hz
  have hl : R - Growth.Y k ≤ W k z := by
    by_contra! h
    have hr : z 4 + z 5 + z 6 + z 7 = R := congrFun (hS.totals z hz) 1
    have hy : Growth.Y k < z 6 := by
      linarith only [hr,h,(lower hk z hn).2,hn 0,hn 1,mul_nonneg ht.le (hn 2)]
    have hd' : 0 < E + R - W k z := by linarith
    rcases hm.eq_or_lt with e|e
    · subst m
      have hp := Core.adp hk hE hS z hz (hb rfl z hz)
      linarith only [he,mul_pos (mul_pos hd hp) (sub_pos.mpr hy)]
    exact (add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hd.le (hn 0))
      (sub_pos.mpr hy).le) (mul_pos e hd')).ne' he
  have hu : R - Growth.Y k ≤ W k x := hl.trans (hmin hx)
  have hx' := hS.nonneg x hx
  have he' : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals x hx) 0
  have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  have hτ : τ k ≤ 1 := by
    rw [τ,div_le_iff₀ (add_pos (hk 3) (hk 4))]
    linarith [hk 4]
  have heq : W k x ≤ x 4 + factor k * E := by
    rw [← he']
    unfold W factor
    linarith only [mul_nonneg hβ.le (hx' 0),
      mul_nonneg (add_pos ha hβ).le (add_nonneg (add_nonneg (hx' 1) (hx' 2)) (hx' 5)),
      mul_nonneg (show 0 ≤ 1 + ratio k + β k by positivity) (hx' 3),
      mul_le_mul_of_nonneg_right hτ (hx' 2)]
  constructor <;> linarith only [hu,heq,hr,hx' 5,hx' 7]

/-- Fast transfer binding reduces the free phosphorylated sensor population
when a reserve of free OmpR remains available. -/
theorem transfer_bound (hk : ∀ i, 0 < k i) (hE : 0 < E) (hm : 0 ≤ m)
    (hS : Core k m E R S) (hb : m = 0 → ∀ z ∈ S, 0 < W k z)
    (hr : Growth.Y k + factor k * E < R)
    (x : State) (hx : x ∈ S) :
    k 5 * x 3 ≤ max (k 4) (k 6) * E / (R - (Growth.Y k + factor k * E)) := by
  obtain ⟨z,hz,hmax⟩ := hS.compact.exists_isMaxOn ⟨x,hx⟩ (continuous_apply 3).continuousOn
  obtain ⟨g,hg,hcl,dg⟩ := hS.lift z hz
  have hloc : IsLocalMax (fun t => g t 3) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hg]
    exact hmax (hcl t)
  have he := hloc.hasDerivAt_eq_zero (hasDerivAt_pi.mp (dg 0) 3)
  norm_num [hg,velocity,envz_field] at he
  have hn := hS.nonneg z hz
  have ht : z 0 + z 1 + z 2 + z 3 + z 5 + z 7 = E := congrFun (hS.totals z hz) 0
  have hu := (acceptor hk hE hm hS hb z hz).1
  rw [le_div_iff₀ (sub_pos.mpr hr)]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (show x 3 ≤ z 3 from hmax hx) (hk 5).le) hu (sub_pos.mpr hr).le
    (mul_nonneg (hk 5).le (hn 3)))
  linarith only [he,mul_nonneg hm (hn 3),mul_le_mul_of_nonneg_right
    (le_max_left (k 4) (k 6)) (hn 2),mul_le_mul_of_nonneg_right (le_max_right (k 4) (k 6)) (hn 5),
    mul_le_mul_of_nonneg_left (show z 2 + z 5 ≤ E by linarith [hn 0,hn 1,hn 3,hn 7])
      (lt_max_of_lt_left (hk 4) : 0 < max (k 4) (k 6)).le]


/-- An explicit choice of the parameter in the cut weights. -/
def fraction (k : Fin 11 → ℝ) (Y : ℝ) :=
  min 1 (min (min (k 0) (k 2)) (min (k 4) (min (k 6) (k 9 + k 10))) / (load k Y + 1))

theorem budget (hk : ∀ i, 0 < k i) (hY : 0 < Y) : Budget k Y (fraction k Y) := by
  have h₀ := hk 0
  have h₁ := hk 1
  have h₂ := hk 2
  have h₃ := hk 3
  have h₄ := hk 4
  have h₆ := hk 6
  have h₇ := hk 7
  have h₈ := hk 8
  have h₉ := hk 9
  have h₁₀ := hk 10
  have hp : 0 < load k Y + 1 := by unfold load; positivity
  have hf : 0 < fraction k Y := by unfold fraction; positivity
  have h : fraction k Y * (load k Y + 1) ≤
      min (min (k 0) (k 2)) (min (k 4) (min (k 6) (k 9 + k 10))) :=
    (le_div_iff₀ hp).mp (min_le_right _ _)
  simp only [le_min_iff] at h
  exact ⟨hf,min_le_left _ _,h.1.1,h.1.2,h.2.1,h.2.2.1,h.2.2.2⟩

/-- Slope used to compare displacement in the sensor pools to displacement
of the total phosphorylated regulator. -/
def slopeBound (k : Fin 11 → ℝ) (q : ℝ) := q ^ 5 / (8 * (k 7 + k 10))

/-- An admissible feedback threshold for the sensor. -/
def limit (k : Fin 11 → ℝ) (q : ℝ) := q ^ 5 / 2 / (2 + 1 / slopeBound k q)

theorem feedback (hk : ∀ i, 0 < k i) (hq : 0 < q) :
    0 < slopeBound k q ∧ 0 < limit k q ∧
    ∀ x, P k x < limit k q → margin k q (slopeBound k q) x := by
  have hD := add_pos (hk 7) (hk 10)
  have hc : 0 < slopeBound k q := by unfold slopeBound; positivity
  refine ⟨hc,by unfold limit; positivity,?_⟩
  intro x hx
  have he : 4 * slopeBound k q * (k 7 + k 10) = q ^ 5 / 2 := by
    unfold slopeBound
    field_simp
    norm_num
  rw [margin,he]
  unfold limit at hx
  rw [lt_div_iff₀ (by positivity)] at hx
  linarith

/-- Two ways to bound the feedback through the regulator. The second
one does not use the transfer association rate. -/
def Test (k : Fin 11 → ℝ) (E R Y q : ℝ) :=
  Growth.Y k + factor k * E ≤ Y ∧ Budget k Y q ∧
    (max (k 5) (k 8) * E < limit k q ∨
      (Growth.Y k + factor k * E < R ∧
       max (k 4) (k 6) * E / (R - (Growth.Y k + factor k * E)) + k 8 * E < limit k q))

theorem isolate (hk : ∀ i, 0 < k i) (hE : 0 < E) (hR : 0 < R) (hm : 0 ≤ m)
    (test : Test k E R Y q) : Isolated k m E R := by
  intro S hS hb
  obtain ⟨hY,b,ht⟩ := test
  obtain ⟨hc,_,h⟩ := feedback hk b.pos
  apply collapse hk hE hR hm b hc hS
    (fun x hx => (acceptor hk hE hm hS hb x hx).2.trans hY) _ hb
  intro x hx
  apply h
  have hn := hS.nonneg x hx
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals _ hx) 0
  unfold P
  rcases ht with h|⟨hr,h⟩
  · apply lt_of_le_of_lt _ h
    linarith only [mul_le_mul_of_nonneg_right (le_max_left (k 5) (k 8)) (hn 3),
      mul_le_mul_of_nonneg_right (le_max_right (k 5) (k 8)) (hn 0),
      mul_le_mul_of_nonneg_left (show x 3 + x 0 ≤ E by linarith [hn 1,hn 2,hn 5,hn 7])
        (lt_max_of_lt_left (hk 5) : 0 < max (k 5) (k 8)).le]
  exact lt_of_le_of_lt (add_le_add (transfer_bound hk hE hm hS hb hr x hx)
    (mul_le_mul_of_nonneg_left (by linarith [hn 1,hn 2,hn 3,hn 5,hn 7]) (hk 8).le)) h


/-- Global asymptotic stability on the admissible starts. At zero dilution
the stability clause is relative to the prescribed totals. -/
def ClassGlobal (k : Fin 11 → ℝ) (m E R : ℝ) : Prop :=
  ∃ x : State, Growth.PositiveSteady k m E R x ∧ envzCons x = ![E, R] ∧
  (∀ y : ℝ → State, admissible m E R (y 0) →
    (∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) →
    Tendsto y atTop (𝓝 x)) ∧
  (∀ A : Set State, IsCompact A → (∀ z ∈ A, admissible m E R z) →
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ y : ℝ → State, y 0 ∈ A →
    (∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) →
    ∀ t, T ≤ t → dist (y t) x < ε) ∧
  (∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ y : ℝ → State, 0 ≤ y 0 →
    (m = 0 → envzCons (y 0) = ![E, R]) → dist (y 0) x < r →
    (∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) →
    ∀ t, 0 ≤ t → dist (y t) x < ε)

theorem class_global (hk : ∀ i, 0 < k i) (hE : 0 < E) (hR : 0 < R) (hm : 0 ≤ m)
    (hs : m = 0 → Growth.Y k < R) (hi : Isolated k m E R) : ClassGlobal k m E R := by
  obtain ⟨x,hat,ht,hn,hw,hv⟩ := attractor hk hE hR hm hs hi
  have hx := interior hk hE hR hm x ht hn hw hv
  have hu := uniform hk hm hE hR hs x hat
  refine ⟨x,hx,ht,?_,hu,stable hk hm hE hR hs x hat hx ht⟩
  intro y hy hd
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨T,_,hT⟩ := hu {y 0} isCompact_singleton (by simpa) ε hε
  exact ⟨T,hT y rfl hd⟩

/-- Either cut test gives global asymptotic stability at every dilution
where the positive equilibrium exists. -/
theorem cut_global (hk : ∀ i, 0 < k i) (hE : 0 < E) (hR : 0 < R) (hm : 0 ≤ m)
    (hs : m = 0 → Growth.Y k < R) (test : Test k E R Y q) : ClassGlobal k m E R :=
  class_global hk hE hR hm hs (isolate hk hE hR hm test)

/-- A positive explicit sensor cutoff independent of both growth and OmpR abundance. -/
def cutoff (k : Fin 11 → ℝ) :=
  min (Growth.Y k / factor k) (limit k (fraction k (2 * Growth.Y k)) / max (k 5) (k 8))

theorem cutoff_pos (hk : ∀ i, 0 < k i) : 0 < cutoff k := by
  have hs := Growth.Y_pos hk
  have b := budget hk (show 0 < 2 * Growth.Y k by positivity)
  exact lt_min (div_pos hs (factor_pos hk))
    (div_pos (feedback hk b.pos).2.1 (lt_max_of_lt_left (hk 5)))

theorem scarce_sensor (hk : ∀ i, 0 < k i) (hE : 0 < E) (hsmall : E < cutoff k) :
    ∀ R m : ℝ, 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) → ClassGlobal k m E R := by
  intro R m hR hm hs
  have hy := Growth.Y_pos hk
  have b := budget hk (show 0 < 2 * Growth.Y k by positivity)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hsmall
  rw [lt_div_iff₀ (factor_pos hk)] at h₁
  rw [lt_div_iff₀ (lt_max_of_lt_left (hk 5)),mul_comm] at h₂
  exact cut_global hk hE hR hm hs ⟨by linarith,b,Or.inl h₂⟩

end LeanTheory.CRN.Design.Critical.Cut
