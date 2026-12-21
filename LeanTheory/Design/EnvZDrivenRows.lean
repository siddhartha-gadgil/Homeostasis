/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZFilterRows
public import LeanTheory.Design.EnvZStockCycle

/-! # Five coupled displacements driven by the removal complex -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {S : Set State} {y : State}

abbrev Row := Fin 6

/-- Normalized potentials for the nucleotide chain followed by two
regulator pools and the removal complex. -/
def changeRows (k : Fin 11 → ℝ) (u : Filters.Index → ℝ) : Row → ℝ :=
  let t := u 3 + u 4
  let z := t + k 4 / (k 3 + k 4) * u 2
  ![z - Sensor.ratio k * u 0,z,t,u 4,u 4 + u 5,u 6]

def value (k : Fin 11 → ℝ) (y : State) (i : Row) (x : State) :=
  changeRows k (fun j => obs y j x) i

def drift (k : Fin 11 → ℝ) (m : ℝ) (y x : State) (u : Row → ℝ) : Row → ℝ :=
  let q := productive k
  let α := Sensor.ratio k
  ![k 0 * (u 1 - u 0) - (k 10 + k 0 * α) * u 5 - m * u 0,
    k 1 * (u 0 - u 1) + k 2 * k 3 / (k 3 + k 4) * (u 2 - u 1) +
      q * (u 3 - u 1) - k 10 * u 5 - m * u 1,
    (k 3 + k 4) * (u 1 - u 2) - k 10 * u 5 - m * u 2,
    k 7 * (u 4 - u 3) - k 10 * u 5 - m * u 3,
    k 5 * x 4 * (u 2 - u 4) - k 5 * y 3 * u 4 + k 6 * (u 3 - u 4) -
      k 10 * u 5 - m * u 4,
    k 8 * x 6 * ((u 1 - u 0) / α - u 5) + k 8 * y 0 * (u 3 - u 5) -
      (k 9 + k 10 + m) * u 5]

theorem transformed (hk : ∀ i, 0 < k i) (m : ℝ) (x y : State)
    (u : Filters.Index → ℝ) (he : u 0 + u 1 + u 2 + u 3 = 0) :
    changeRows k (rhs k m y x u) = drift k m y x (changeRows k u) := by
  have hb := hk 1
  have hc := hk 2
  have hd := hk 3
  have hf := hk 4
  have hu : u 1 = -(u 0 + u 2 + u 3) := by linarith only [he]
  funext i
  fin_cases i <;> norm_num [changeRows,rhs,drift,productive,Sensor.ratio,hu] <;>
    field_simp <;> first | ring1 | simp


theorem coordinates (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S) (x) (hx : x ∈ S) :
    changeRows k (fun j => Filters.speed k m E R j x) =
      drift k m y x (fun i => value k y i x) := by
  simp_rw [equation hm hy hS x hx]
  apply transformed hk
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals x hx) 0
  have he' : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  norm_num [obs,Filters.read]
  linarith only [he,he']

theorem peaks_exist (hS : Core k m E R S) (hne : S.Nonempty) (y : State) :
    ∃ M : Row → ℝ, ∀ i, Peak S (value k y i) (M i) := by
  have hc (i : Row) : Continuous (value k y i) := by
    change Continuous (fun x => value k y i x)
    fin_cases i <;> norm_num [value,changeRows,obs,Filters.read] <;> fun_prop
  choose M h using fun i => peak hS.compact hne (hc i).continuousOn
  exact ⟨M,h⟩

theorem tangent (i : Row) {g : ℝ → State} {v : State} (h : HasDerivAt g v 0) :
    HasDerivAt (fun t => value k y i (g t)) (changeRows k (Filters.read v) i) 0 := by
  have hu := fun j => Filters.derivative y j h
  have ht := (hu 3).add (hu 4)
  have hz := ht.add ((hu 2).const_mul (k 4 / (k 3 + k 4)))
  fin_cases i
  · exact hz.sub ((hu 0).const_mul (Sensor.ratio k))
  · exact hz
  · exact ht
  · exact hu 4
  · exact (hu 4).add (hu 5)
  · exact hu 6

theorem oriented_peak (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    {M : Row → ℝ} (h : ∀ i, Peak S (value k y i) (M i)) (i : Row) :
    ∃ x ∈ S, ∃ u : Row → ℝ, (∀ j, -M j ≤ u j ∧ u j ≤ M j) ∧ u i = M i ∧
      drift k m y x u i = 0 := by
  obtain ⟨x,hx,he⟩ := (h i).attained
  obtain ⟨g,hg,hc,hd⟩ := hS.lift x hx
  have h₁ := hd 0
  rw [hg] at h₁
  have hz := stationary (du := fun z => changeRows k (fun j => Filters.speed k m E R j z) i)
    hx (fun z hz => ((h i).bound z hz).trans he.ge) g hg hc (tangent i h₁)
  rw [coordinates hk hm hy hS x hx] at hz
  rcases le_total 0 (value k y i x) with hp|hp
  · exact ⟨x,hx,fun j => value k y j x,fun j => abs_le.mp ((h j).bound x hx),
      (abs_of_nonneg hp).symm.trans he,hz⟩
  refine ⟨x,hx,fun j => -value k y j x,fun j => abs_le.mp ?_,
    (abs_of_nonpos hp).symm.trans he,?_⟩
  · rw [abs_neg]
    exact (h j).bound x hx
  have heq : drift k m y x (fun j => -value k y j x) i =
      -drift k m y x (fun j => value k y j x) i := by
    fin_cases i <;> norm_num [drift] <;> ring
  rw [heq,hz,neg_zero]

theorem recover (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    {x : State} (hx : x ∈ S) (hv : ∀ i, value k y i x = 0) : x = y := by
  let u := fun j => obs y j x
  have h (i) : changeRows k u i = 0 := hv i
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  have h₄ := h 4
  have h₅ := h 5
  norm_num [changeRows] at h₀ h₁ h₂ h₃ h₄ h₅
  have ha : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
    (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
  have hb : 0 < k 4 / (k 3 + k 4) := div_pos (hk 4) (add_pos (hk 3) (hk 4))
  have hx₀ : u 0 = 0 := (mul_eq_zero.mp (show Sensor.ratio k * u 0 = 0 by
    linarith only [h₀,h₁])).resolve_left ha.ne'
  have hx₂ : u 2 = 0 := (mul_eq_zero.mp (show k 4 / (k 3 + k 4) * u 2 = 0 by
    linarith only [h₁,h₂])).resolve_left hb.ne'
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals x hx) 0
  have he' : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hu : u 0 + u 1 + u 2 + u 3 = 0 := by
    norm_num [u,obs,Filters.read]
    linarith only [he,he']
  apply identify hS (equilibrium_totals hm y hy.2) x hx
  intro i _
  change u i = 0
  fin_cases i <;> norm_num <;> linarith only [hx₀,hx₂,h₂,h₃,h₄,h₅,hu]

end LeanTheory.CRN.Design.Critical.Driven
