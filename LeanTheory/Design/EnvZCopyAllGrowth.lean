/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZCopyResidual

/-! # A single sensor cutoff for all growth, transfer binding and regulator totals -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy.Center

open Phase Sensor Filter Set

variable {k : Fin 11 → ℝ} {m E R B : ℝ}

/-- A bound on occupied ADP-bound sensor over compact limiting sets suffices. -/
theorem occupancy (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hlo : R ≤ Growth.Y k / 2) (hB : 0 < B)
    (hb : ∀ S, Core k m E R S → ∀ x ∈ S, x 0 ≤ B)
    (h : k 8 * B * gain k < m / 2) : Global k m E R := by
  obtain ⟨y,hy⟩ := Growth.equilibrium_exists hk hm hE hR
  have ht := equilibrium_totals hm y hy.2
  have hr : y 4 + y 5 + y 6 + y 7 = R := congrFun ht 1
  have hs := Growth.Y_pos hk
  let θ := y 6 / Growth.Y k
  have ho : y 6 = θ * Growth.Y k := (div_mul_cancel₀ _ hs.ne').symm
  have hθ : 0 < θ := div_pos (hy.1 6) hs
  have hθ' : θ ≤ 1 / 2 := (div_le_iff₀ hs).mpr (by linarith only [hr,hlo,hy.1 4,hy.1 5,hy.1 7])
  have hu : θ < 1 := by linarith
  have hp := add_pos (add_pos (add_pos (hk 9) (hk 10)) hm)
    (mul_pos hθ (mul_pos (hk 8) hs))
  have hl : k 8 * B * gain k < (1 - θ) * m := by
    linarith only [h,mul_le_mul_of_nonneg_right hθ' hm.le]
  have hbal : balanced k m B θ := by
    unfold balanced
    linarith only [mul_le_mul_of_nonneg_left (gain_bound hk hm hθ.le hu)
      (mul_pos (hk 8) hB).le,mul_lt_mul_of_pos_right hl hp]
  obtain ⟨t,c⟩ := balance hk hm hθ.le hu hbal
  exact global_of_attractor hk hm hE hR y hy (attract_bound hk c hb y hy ht ho)

/-- Uniform over the entire positive transfer binding axis, all regulator
totals and every positive dilution rate, in any simultaneous scaling limit. -/
theorem all_growth (hk : ∀ i, 0 < k i) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ b E R m : ℝ, 0 < b → 0 < E → E < ρ → 0 < R → 0 < m →
      Global (Function.update k 5 b) m E R := by
  obtain ⟨a,C,L,ha,hC,hL,h⟩ := joint hk
  have hs := Growth.Y_pos hk
  obtain ⟨r,hr,hg⟩ := uniform_gauge hk (half_pos hs) (half_lt_self hs)
    (show 0 < 2 * C by positivity) (show 0 < 2 / L by positivity)
  have hp : 0 < gain k := lt_max_of_lt_left (by norm_num)
  have hd := hk 8
  refine ⟨min a (min (Growth.Y k / 2 / C) (r / (4 * k 8 * gain k * (1+C)))),
    by positivity,?_⟩
  intro b E R m hb hE he hR hm
  by_contra hf
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp he
  obtain ⟨he₃,he₄⟩ := lt_min_iff.mp he₂
  obtain ⟨hreg,hbind⟩ := h b E R m hb hE he₁ hR hm hf
  rw [lt_div_iff₀ hC,mul_comm] at he₃
  rw [lt_div_iff₀ (by positivity)] at he₄
  have h₁ : 1 ≤ E / 2 * (2 / L) * b := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hL]
    linarith only [hbind]
  obtain ⟨p,hp'⟩ := hg b E (C * E) hE h₁ he₃.le (by linarith)
  let B := 2 * m * (E + C * E) / r
  have hB : 0 < B := by unfold B; positivity
  have hj := rebind hk hb
  apply hf
  apply occupancy hj hm hE hR (hreg.trans he₃.le) hB
  · intro S hS x hx
    have hn := hS.nonneg x hx
    have ht := (lower hj x hn).2
    have hw := p.trap hm.le hreg hS x hx
    rw [hp'] at hw
    have hx' : x 0 ≤ W (Function.update k 5 b) x := by
      linarith only [ht,hn 1,hn 4,hn 5,hn 7,mul_nonneg (coeff hj).2.1.le (hn 2)]
    exact hx'.trans ((le_div_iff₀ hr).mpr (by rw [mul_comm]; exact hw))
  · change k 8 * (2 * m * (E + C * E) / r) * gain k < m / 2
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_lt_iff₀ hr]
    linarith only [mul_lt_mul_of_pos_left he₄ hm]

/-- The same cutoff can include the supercritical closed classes. -/
theorem uniform_sensor (hk : ∀ i, 0 < k i) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ b E R m : ℝ, 0 < b → 0 < E → E < ρ → 0 < R → 0 ≤ m →
      (m = 0 → Growth.Y k < R) → Cut.ClassGlobal (Function.update k 5 b) m E R := by
  obtain ⟨a,ha,h⟩ := all_growth hk
  obtain ⟨u,δ,σ,hu,hδ,hσ,hcl⟩ := uniform_binding hk
  refine ⟨min a u,lt_min ha hu,?_⟩
  intro b E R m hb hE he hR hm hs
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp he
  rcases hm.eq_or_lt with hh|hh
  · subst m
    exact hcl b E R 0 hb hE h₂ hR (by linarith [hs rfl]) le_rfl (mul_pos hσ hE) hs
  obtain ⟨x,hx,ht,hat,hun,hst⟩ := h b E R m hb hE h₁ hR hh
  refine ⟨x,hx,ht,?_,?_,?_⟩
  · exact fun y hy => hat y hy.1
  · exact fun A hc hn => hun A hc (fun z hz => (hn z hz).1)
  intro ε hε
  obtain ⟨r,hr,hr'⟩ := hst ε hε
  exact ⟨r,hr,fun y hy _ => hr' y hy⟩

end LeanTheory.CRN.Design.Critical.Copy.Center
