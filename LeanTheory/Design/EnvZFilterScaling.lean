/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZFilterScarcity

/-! # A cutoff in association rate times the smaller protein total -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Filters

open Phase Sensor Filter Set
open scoped Topology

variable {k : Fin 11 → ℝ} {m E R b a : ℝ}

/-- Replace both bimolecular association constants. -/
def bind (k : Fin 11 → ℝ) (b a : ℝ) := Function.update (Function.update k 8 a) 5 b

theorem bind_pos (hk : ∀ i, 0 < k i) (hb : 0 < b) (ha : 0 < a) :
    ∀ i, 0 < bind k b a i := by
  apply Copy.Center.rebind _ hb
  intro i
  by_cases hi : i = 8
  · simpa [hi] using ha
  simpa [hi] using hk i

theorem scale_field (k : Fin 11 → ℝ) (b m E R : ℝ) (ha : 0 < a) (x : State) :
    velocity (bind k (b / a) 1) m (a * E) (a * R) (a • x) =
      a • velocity (bind k b a) m E R x := by
  funext i
  fin_cases i <;> norm_num [velocity,envz_field,bind,Function.update_apply] <;>
    field_simp

theorem scale_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hb : 0 < b) (ha : 0 < a)
    (h : Global (bind k (b / a) 1) m (a * E) (a * R)) : Global (bind k b a) m E R := by
  have hj := bind_pos hk hb ha
  obtain ⟨x,hx⟩ := Growth.equilibrium_exists hj hm hE hR
  obtain ⟨z,_,_,hat,hu,_⟩ := h
  have hn (u : State) (hn : 0 ≤ u) : 0 ≤ a • u := fun i => mul_nonneg ha.le (hn i)
  have heq : a • x = z := by
    refine tendsto_nhds_unique (show Tendsto (fun _ : ℝ => a • x) atTop (𝓝 (a • x)) from
      tendsto_const_nhds) ?_
    apply hat (fun _ => a • x) (hn x (fun i => (hx.1 i).le))
    intro t _
    rw [scale_field k b m E R ha,show velocity (bind k b a) m E R x = 0 from funext hx.2,
      smul_zero]
    exact hasDerivAt_const _ _
  subst z
  apply global_of_attractor hj hm hE hR x hx
  intro S hS _ y hy
  obtain ⟨g,hg,hc,hd⟩ := hS.lift y hy
  have he : a • y = a • x := by
    by_contra hne
    have hp := dist_pos.mpr hne
    obtain ⟨T,_,ht⟩ := hu ((fun u => a • u) '' S)
      (hS.compact.image (by fun_prop)) (by
        rintro _ ⟨u,hz,rfl⟩
        exact hn _ (hS.nonneg _ hz)) _ hp
    have hpath (t : ℝ) (_ : 0 ≤ t) : HasDerivAt (fun s => a • g (s - T))
        (velocity (bind k (b / a) 1) m (a * E) (a * R) (a • g (t - T))) t := by
      rw [scale_field k b m E R ha]
      refine HasDerivAt.const_smul (f := fun s => g (s - T)) a ?_
      simpa only [Function.comp_def,one_smul] using!
        (hd (t - T)).scomp t ((hasDerivAt_id' t).sub_const T)
    have hh := ht (fun s => a • g (s - T)) ⟨_,hc _,rfl⟩ hpath T le_rfl
    rw [sub_self,hg] at hh
    exact (lt_irrefl _) hh
  exact smul_right_injective _ ha.ne' he

/-- The threshold depends only on the nine first-order constants. -/
theorem scaled_axes (hk : ∀ i, 0 < k i) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ b a E R m : ℝ, 0 < b → 0 < a → 0 < E → 0 < R →
      a * min E R < ρ → 0 < m → Global (bind k b a) m E R := by
  have hu : ∀ i, 0 < Function.update k 8 1 i := by
    intro i
    by_cases hi : i = 8
    · simp [hi]
    simpa [hi] using hk i
  obtain ⟨ρ,hρ,h⟩ := either_axis hu
  refine ⟨ρ,hρ,?_⟩
  intro b a E R m hb ha hE hR he hm
  rw [mul_min_of_nonneg _ _ ha.le] at he
  exact scale_global hk hm hE hR hb ha (h _ _ _ _ (div_pos hb ha) (mul_pos ha hE)
    (mul_pos ha hR) he hm)

end LeanTheory.CRN.Design.Critical.Filters
