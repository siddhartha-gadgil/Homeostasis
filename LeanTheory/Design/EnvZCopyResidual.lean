/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZCopyInterior

/-! # Reduction of the remaining scarce sensor regime to joint scarcity -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy.Center

open Phase Sensor Filter Set

variable {k : Fin 11 → ℝ} {m E R b : ℝ}

theorem global_of_class (hm : 0 < m) (h : Cut.ClassGlobal k m E R) : Global k m E R := by
  obtain ⟨x,hx,ht,ha,hu,hs⟩ := h
  refine ⟨x,hx,ht,?_,?_,?_⟩
  · exact fun y hy => ha y ⟨hy,fun h => (hm.ne' h).elim⟩
  · exact fun A hc hn => hu A hc (fun z hz => ⟨hn z hz,fun h => (hm.ne' h).elim⟩)
  intro ε he
  obtain ⟨r,hr,h⟩ := hs ε he
  exact ⟨r,hr,fun y hy => h y hy (fun h => (hm.ne' h).elim)⟩

theorem rebind (hk : ∀ i, 0 < k i) (hb : 0 < b) :
    ∀ i, 0 < Function.update k 5 b i := by
  intro i
  by_cases hi : i = 5
  · simpa [hi] using hb
  simpa [hi] using hk i

theorem steady_balance (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (y : State) (hy : Growth.PositiveSteady k m E R y) :
    m * (y 6 - Cut.factor k * E) ≤ k 8 * β k * y 0 * (Growth.Y k - y 6) ∧
    k 8 * β k * y 0 * (Growth.Y k - y 6) ≤ m * (E + y 6) := by
  have ht := equilibrium_totals hm y hy.2
  have hr : y 4 + y 5 + y 6 + y 7 = R := congrFun ht 1
  have hd := drift (m := m) (E := E) (R := R) hk y
  rw [show velocity k m E R y = 0 from funext hy.2,show W k 0 = 0 by simp [W]] at hd
  obtain ⟨h₁,h₂⟩ := comparison hk y (fun i => (hy.1 i).le) ht
  constructor
  · linarith only [hd,mul_le_mul_of_nonneg_left h₂ hm.le,
      mul_le_mul_of_nonneg_left (show y 4 + y 6 ≤ E + R by
        have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun ht 0
        linarith [hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]) hm.le]
  linarith only [hd,mul_le_mul_of_nonneg_left h₁ hm.le]

theorem below_or_stable (hk : ∀ i, 0 < k i) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ b E R m : ℝ, 0 < b → 0 < E → E < ρ →
      0 < R → 0 < m → ∀ y : State, Growth.PositiveSteady (Function.update k 5 b) m E R y →
      ¬Global (Function.update k 5 b) m E R → y 6 ≤ C * E := by
  obtain ⟨a,δ,σ,ha,hδ,hσ,h⟩ := uniform_binding hk
  have hs := Growth.Y_pos hk
  have hf := Cut.factor_pos hk
  have hp := (coeff hk).2.2.2
  let l := min (1 / 4) (min (δ / Growth.Y k) (σ / (4 * (k 8 * β k))))
  have hl : 0 < l := by unfold l; positivity
  obtain ⟨r,hr,hi⟩ := interior_global hk hl
  refine ⟨min a (Growth.Y k / 4 / Cut.factor k),Growth.Y k / r,by positivity,
    by positivity,?_⟩
  intro b E R m hb hE he hR hm y hy hn
  have hj := rebind hk hb
  have ht := equilibrium_totals hm y hy.2
  have hyE : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun ht 0
  have hyR : y 4 + y 5 + y 6 + y 7 = R := congrFun ht 1
  let θ := y 6 / Growth.Y k
  have ho : y 6 = θ * Growth.Y k := (div_mul_cancel₀ _ hs.ne').symm
  have hθ : 0 < θ := div_pos (hy.1 6) hs
  rcases le_or_gt θ (1 - l) with hu|hu
  · have hr' := not_lt.mp (fun h' => hn (hi b E R m θ hb hE h' hR hm hθ hu y hy ho))
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    linarith only [mul_le_mul_of_nonneg_right hr' hs.le,congrArg (fun x => x * r) ho]
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp he
  rw [lt_div_iff₀ hf] at he₂
  have h₁ : l ≤ 1/4 := min_le_left _ _
  have h₂ : l * Growth.Y k ≤ δ := (le_div_iff₀ hs).mp
    ((min_le_right _ _).trans (min_le_left _ _))
  have h₃ : l * (4 * (k 8 * β k)) ≤ σ := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  have hy' : (1 - l) * Growth.Y k < y 6 := by rw [ho]; exact mul_lt_mul_of_pos_right hu hs
  have hreg : Growth.Y k - δ ≤ R := by linarith only [hy',h₂,hyR,hy.1 4,hy.1 5,hy.1 7]
  have hd : m * (y 6 - Cut.factor k * E) ≤ k 8 * β k * y 0 * (Growth.Y k - y 6) :=
    (steady_balance hj hm y hy).1
  have hsmall : m < σ * E := by
    apply lt_of_mul_lt_mul_right _ hs.le
    have hy₀ : y 0 ≤ E := by linarith only [hyE,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
    have hw : Growth.Y k / 2 ≤ y 6 - Cut.factor k * E := by
      linarith only [hy',he₂,mul_le_mul_of_nonneg_right h₁ hs.le]
    linarith only [hd,mul_le_mul_of_nonneg_left hw hm.le,
      mul_lt_mul_of_pos_left hy' (mul_pos hp (hy.1 0)),
      mul_le_mul_of_nonneg_right h₃ (mul_pos (hy.1 0) hs).le,
      mul_le_mul_of_nonneg_right hy₀ (mul_pos hσ hs).le,mul_pos hm hs]
  exact (hn (global_of_class hm (h b E R m hb hE he₁ hR hreg hm.le hsmall
    (fun heq => (hm.ne' heq).elim)))).elim


theorem slope_pos (hk : ∀ i, 0 < k i) : 0 < slope k := by
  have hs := Growth.Y_pos hk
  have hg : 0 < gain k := lt_max_of_lt_left (by norm_num)
  have hf : 0 < supply k := div_pos (mul_pos (hk 2) (hk 4))
    (add_pos (add_pos (hk 2) (hk 3)) (hk 4))
  exact add_pos (div_pos hf hs) (mul_pos (hk 8) hg)

/-- At small sensor concentration a failure requires joint scarcity and
a transfer rate at least inversely proportional to the sensor concentration. -/
theorem joint (hk : ∀ i, 0 < k i) :
    ∃ ρ C L : ℝ, 0 < ρ ∧ 0 < C ∧ 0 < L ∧ ∀ b E R m : ℝ, 0 < b → 0 < E → E < ρ →
      0 < R → 0 < m → ¬Global (Function.update k 5 b) m E R →
      R ≤ C * E ∧ L ≤ b * E := by
  obtain ⟨a,C,ha,hC,h⟩ := below_or_stable hk
  have hs := Growth.Y_pos hk
  have hf := Cut.factor_pos hk
  have hp := (coeff hk).2.2.2
  have hd := hk 8
  have hu := slope_pos hk
  let L := Cut.limit k (Cut.fraction k (2 * Growth.Y k))
  have hl : 0 < L := (Cut.feedback hk
    (Cut.budget hk (show 0 < 2 * Growth.Y k by positivity)).pos).2.1
  let w := passage hk hl
  have hw := w.pos.1
  have hh := w.pos.2.2.2.2
  have h₀ := hk 0
  have hn : 0 < w.N := by unfold Passage.N; positivity
  let P := k 8 * β k * (Growth.Y k / 2)
  have hP : 0 < P := by unfold P; positivity
  let B := w.N * slope k * (1 + C) + P * slope k * w.a
  have hB : 0 < B := by unfold B; positivity
  refine ⟨min (min a (Growth.Y k / Cut.factor k)) (min (L / k 8)
    (min (Growth.Y k / 2 / C) (P / B))),C+2,L,by positivity,by positivity,hl,?_⟩
  intro b E R m hb hE he hR hm hfail
  let j := Function.update k 5 b
  have hj := rebind hk hb
  obtain ⟨⟨he₁,he₂⟩,he₃,he₄,he₅⟩ := (show (E < a ∧ E < Growth.Y k / Cut.factor k) ∧
      E < L / k 8 ∧ E < Growth.Y k / 2 / C ∧ E < P / B by simpa only [lt_min_iff] using he)
  have hbind : L ≤ b * E := by
    by_contra! ht
    apply hfail
    apply global_of_class hm
    apply Cut.scarce_sensor hj hE _ R m hR hm.le (fun h' => (hm.ne' h').elim)
    unfold Cut.cutoff
    apply lt_min he₂
    rw [lt_div_iff₀ (lt_max_of_lt_left (hj 5)),mul_comm,max_mul_of_nonneg _ _ hE.le]
    rw [lt_div_iff₀ hd,mul_comm] at he₃
    exact max_lt ht he₃
  refine ⟨?_,hbind⟩
  obtain ⟨y,hy⟩ := Growth.equilibrium_exists hj hm hE hR
  have hy₆ := h b E R m hb hE he₁ hR hm y hy hfail
  have hm' : m < slope k * E := lt_of_not_ge (fun h' => hfail (linear_global hj hE hR h'))
  have ht := equilibrium_totals hm y hy.2
  have hyE : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun ht 0
  have hyR : y 4 + y 5 + y 6 + y 7 = R := congrFun ht 1
  by_contra! hreg
  have hr : E ≤ y 4 := by linarith only [hreg,hyE,hyR,hy₆,hy.1 0,hy.1 1,hy.1 2,hy.1 3]
  rw [lt_div_iff₀ hC] at he₄
  have hy' : y 6 ≤ Growth.Y k / 2 := by linarith only [hy₆,he₄]
  have hg := (passage hj hl).drift_le hj hl hm.le y (fun i => (hy.1 i).le) ht
    (hbind.trans (mul_le_mul_of_nonneg_left hr hb.le)) (hy'.trans (half_lt_self hs).le)
  rw [show velocity j m E R y = 0 from funext hy.2] at hg
  have hg' : 0 ≤ -E + w.N * y 0 + m * E * w.a := by
    rw [show (passage hj hl).G 0 = 0 by simp [Passage.G]] at hg
    exact hg
  have hbal : k 8 * β k * y 0 * (Growth.Y k - y 6) ≤ m * (E + y 6) :=
    (steady_balance hj hm y hy).2
  have hbound : P * y 0 ≤ slope k * (1 + C) * E * E := by
    unfold P
    linarith only [hbal,mul_le_mul_of_nonneg_left hy' (mul_pos hp (hy.1 0)).le,
      mul_le_mul_of_nonneg_left hy₆ hm.le,
      mul_lt_mul_of_pos_right hm' (show 0 < E + C * E by positivity)]
  rw [lt_div_iff₀ hB] at he₅
  unfold B at he₅
  linarith only [mul_le_mul_of_nonneg_left hg' hP.le,
    mul_le_mul_of_nonneg_left hbound hn.le,mul_lt_mul_of_pos_right he₅ hE,
    mul_lt_mul_of_pos_right hm' (show 0 < P * E * w.a by positivity)]

end LeanTheory.CRN.Design.Critical.Copy.Center
