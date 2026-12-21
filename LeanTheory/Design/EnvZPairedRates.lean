/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZOutputExample

/-! # Recovering rate constants from two positive equilibria -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Paired

open Phase Sensor

/-- The common determinant of a growing balance and its closed counterpart. -/
def gap (u v U V : ℝ) := u * V - U * v

def forward (u v U V w : ℝ) := w * V / gap u v U V
def backward (u v U V w : ℝ) := w * U / gap u v U V

/-- A positive growth loss breaks the degeneracy of each closed flux pair. -/
theorem identify_pair {u v U V w g d m : ℝ} (hg : 0 < g) (hm : 0 < m)
    (hw : 0 < w) (hv : 0 < V)
    (hh : g * u = d * v + m * w) (hc : g * U = d * V) :
    0 < gap u v U V ∧ m * forward u v U V w = g ∧ m * backward u v U V w = d := by
  have h₁ : g * gap u v U V = m * (w * V) := by
    unfold gap
    linarith only [congrArg (fun t => t * V) hh,congrArg (fun t => t * v) hc]
  have hp := pos_of_mul_pos_right (h₁.symm ▸ mul_pos hm (mul_pos hw hv) :
    0 < g * gap u v U V) hg.le
  refine ⟨hp,?_,?_⟩
  · unfold forward
    rw [← mul_div_assoc,div_eq_iff hp.ne',h₁]
  unfold backward
  rw [← mul_div_assoc,div_eq_iff hp.ne']
  unfold gap
  linarith only [congrArg (fun t => t * U) hh,congrArg (fun t => t * u) hc]

/-- Estimated rates in units of the positive dilution rate, from
growing state x and closed state z. -/
def recovered (x z : State) : Fin 11 → ℝ :=
  let B := forward (x 1) (x 0) (z 1) (z 0) (x 0 + x 7)
  let A := backward (x 1) (x 0) (z 1) (z 0) (x 0 + x 7)
  let C := forward (x 1) (x 2) (z 1) (z 2) (x 2)
  let DF := backward (x 1) (x 2) (z 1) (z 2) (x 2)
  let J := forward (x 5) (x 7) (z 5) (z 7) (x 6 + x 7)
  let O := backward (x 5) (x 7) (z 5) (z 7) (x 6 + x 7)
  let b := forward (x 3 * x 4) (x 5) (z 3 * z 4) (z 5) (x 5)
  let IJ := backward (x 3 * x 4) (x 5) (z 3 * z 4) (z 5) (x 5)
  let k := forward (x 0 * x 6) (x 7) (z 0 * z 6) (z 7) (x 7)
  let NO := backward (x 0 * x 6) (x 7) (z 0 * z 6) (z 7) (x 7)
  let F := (J * x 5 + x 3 + x 5) / x 2
  ![A,B,C,DF-F,F,b,IJ-J,J,k,NO-O,O]

variable {k : Fin 11 → ℝ} {m E R : ℝ} {x z : State}

structure Gaps (x z : State) : Prop where
  adp : 0 < gap (x 1) (x 0) (z 1) (z 0)
  atp : 0 < gap (x 1) (x 2) (z 1) (z 2)
  flux : 0 < gap (x 5) (x 7) (z 5) (z 7)
  transfer : 0 < gap (x 3 * x 4) (x 5) (z 3 * z 4) (z 5)
  removal : 0 < gap (x 0 * x 6) (x 7) (z 0 * z 6) (z 7)

theorem recovery (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hx : Growth.PositiveSteady k m E R x) (hz : envzNet.IsPosSteadyState k z) :
    Gaps x z ∧ ∀ i, m * recovered x z i = k i := by
  have hx₀ := hx.2 0
  have hx₂ := hx.2 2
  have hx₃ := hx.2 3
  have hx₅ := hx.2 5
  have hx₆ := hx.2 6
  have hx₇ := hx.2 7
  have hz₀ := congrFun hz.2 0
  have hz₂ := congrFun hz.2 2
  have hz₅ := congrFun hz.2 5
  have hz₆ := congrFun hz.2 6
  have hz₇ := congrFun hz.2 7
  norm_num [envz_field] at hx₀ hx₂ hx₃ hx₅ hx₆ hx₇ hz₀ hz₂ hz₅ hz₆ hz₇
  obtain ⟨h₁,hB,hA⟩ := identify_pair (u := x 1) (v := x 0) (U := z 1) (d := k 0)
    (hk 1) hm (add_pos (hx.1 0) (hx.1 7)) (hz.1 0)
    (by linarith only [hx₀,hx₇]) (by linarith only [hz₀,hz₇])
  obtain ⟨h₂,hC,hDF⟩ := identify_pair (u := x 1) (v := x 2) (U := z 1) (d := k 3 + k 4)
    (hk 2) hm (hx.1 2) (hz.1 2) (by linarith only [hx₂]) (by linarith only [hz₂])
  obtain ⟨h₃,hJ,hO⟩ := identify_pair (u := x 5) (v := x 7) (U := z 5) (d := k 10)
    (hk 7) hm (add_pos (hx.1 6) (hx.1 7)) (hz.1 7)
    (by linarith only [hx₆,hx₇]) (by linarith only [hz₆,hz₇])
  obtain ⟨h₄,hb,hIJ⟩ := identify_pair (u := x 3 * x 4) (v := x 5) (U := z 3 * z 4)
    (d := k 6 + k 7) (hk 5) hm (hx.1 5) (hz.1 5)
    (by linarith only [hx₅]) (by linarith only [hz₅])
  obtain ⟨h₅,hk',hNO⟩ := identify_pair (u := x 0 * x 6) (v := x 7) (U := z 0 * z 6)
    (d := k 9 + k 10) (hk 8) hm (hx.1 7) (hz.1 7)
    (by linarith only [hx₇]) (by linarith only [hz₇])
  have hF : m * ((forward (x 5) (x 7) (z 5) (z 7) (x 6 + x 7) * x 5 + x 3 + x 5)
      / x 2) = k 4 := by
    rw [← mul_div_assoc,div_eq_iff (hx.1 2).ne']
    linarith only [hx₃,hx₅,congrArg (fun t => t * x 5) hJ]
  refine ⟨⟨h₁,h₂,h₃,h₄,h₅⟩,?_⟩
  intro i
  fin_cases i <;> norm_num [recovered] <;>
    first | assumption | linarith only [hDF,hF,hIJ,hJ,hNO,hO]


/-- If growth is known, the full positive pair determines every rate.
With two possible growth values the two vectors differ by a common scale. -/
theorem relative_unique (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hx : Growth.PositiveSteady k m E R x) (hz : envzNet.IsPosSteadyState k z)
    {j : Fin 11 → ℝ} {n E' R' : ℝ} (hj : ∀ i, 0 < j i) (hn : 0 < n)
    (hx' : Growth.PositiveSteady j n E' R' x) (hz' : envzNet.IsPosSteadyState j z) :
    ∀ i, n * k i = m * j i := by
  intro i
  rw [← (recovery hk hm hx hz).2 i,← (recovery hj hn hx' hz').2 i]
  ring

theorem unique (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hx : Growth.PositiveSteady k m E R x) (hz : envzNet.IsPosSteadyState k z)
    {j : Fin 11 → ℝ} (hj : ∀ i, 0 < j i)
    (hx' : Growth.PositiveSteady j m E R x) (hz' : envzNet.IsPosSteadyState j z) :
    k = j := by
  funext i
  exact mul_left_cancel₀ hm.ne' (relative_unique hk hm hx hz hj hm hx' hz' i)

/-- Only free sensor, ADP-bound sensor, the two complexes and growing
free output enter this expression for the competition odds. -/
def odds (x z : State) :=
  backward (x 5) (x 7) (z 5) (z 7) (x 6 + x 7) * z 7 /
    (backward (x 1) (x 0) (z 1) (z 0) (x 0 + x 7) * z 0)

theorem closed_flux (hk : ∀ i, 0 < k i) (hz : envzNet.IsPosSteadyState k z) :
    Sensor.ratio k * (k 0 * z 0) = k 10 * z 7 := by
  have ha := envz_steady_OmpRP hk hz
  have hn := congrFun hz.2 7
  norm_num [envz_field] at hn
  rw [ha] at hn
  have h₁ := hk 1
  have h₃ := hk 3
  have h₄ := hk 4
  have h₈ := hk 8
  have h₉ := hk 9
  have h₁₀ := hk 10
  unfold envzACRValue at hn
  unfold Sensor.ratio
  field_simp at hn ⊢
  apply mul_left_cancel₀ (add_pos h₉ h₁₀).ne'
  linarith only [hn]

theorem odds_eq (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hx : Growth.PositiveSteady k m E R x) (hz : envzNet.IsPosSteadyState k z) :
    odds x z = Sensor.ratio k := by
  have hO := (recovery hk hm hx hz).2 10
  have hA := (recovery hk hm hx hz).2 0
  norm_num [recovered] at hO hA
  have hp := pos_of_mul_pos_right ((hk 0).trans_eq hA.symm) hm.le
  unfold odds
  rw [div_eq_iff (mul_pos hp (hz.1 0)).ne']
  apply mul_left_cancel₀ hm.ne'
  linarith only [closed_flux hk hz,congrArg (fun v => v * z 7) hO,
    congrArg (fun v => Sensor.ratio k * v * z 0) hA]

/-- A stability comparison on paired equilibria with identical kinetics.
Neither a transient observation nor a numerical growth rate is needed. -/
theorem paired_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hz : envzNet.IsPosSteadyState k z) {P : ℝ}
    (hr : 35 * E ≤ R) (hf : x 6 + x 7 = P) (hu : P ≤ 0.30 * R)
    (hs : z 6 + z 7 ≤ 1.2 * P)
    (ha : (7 * E ≤ P ∧ odds x z ≤ 1.6) ∨ (8.4 * E ≤ P ∧ odds x z ≤ 2)) :
    Cut.ClassGlobal k m E R := by
  rw [odds_eq hk hm hx hz] at ha
  have he : z 6 = Growth.Y k := envz_steady_OmpRP hk hz
  exact Damping.output_pools hk hm.le hE hx tx hr hf hu
    (by linarith only [he,hs,hz.1 7]) ha


/-- Clearing the two strictly positive determinants avoids dividing by
estimated rates when checking a proposed bound. -/
theorem odds_le (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hx : Growth.PositiveSteady k m E R x) (hz : envzNet.IsPosSteadyState k z) (b : ℝ) :
    odds x z ≤ b ↔
      (x 6 + x 7) * z 5 * z 7 * gap (x 1) (x 0) (z 1) (z 0) ≤
        b * ((x 0 + x 7) * z 1 * z 0) * gap (x 5) (x 7) (z 5) (z 7) := by
  have h := (recovery hk hm hx hz).1
  have ha := h.adp
  have hf := h.flux
  have hp := mul_pos (div_pos (mul_pos (add_pos (hx.1 0) (hx.1 7)) (hz.1 1)) ha) (hz.1 0)
  unfold odds backward
  rw [div_le_iff₀ hp,div_mul_eq_mul_div,div_mul_eq_mul_div,← mul_div_assoc,
    div_le_div_iff₀ hf ha]

open Damping.OutputExample in
theorem example_pair :
    let z := envzSteady rates 0.0001 1
    Gaps point z ∧ odds point z ≤ 2 ∧ z 6 + z 7 ≤ 1.2 * (point 6 + point 7) ∧
      Cut.ClassGlobal rates 1 1 35 := by
  intro z
  obtain ⟨hk,hx,tx,hp⟩ := balances
  obtain ⟨_,hz,hs,ha,_⟩ := separation
  have ho : odds point z ≤ 2 := (odds_eq hk one_pos hx hz).trans_le ha
  exact ⟨(recovery hk one_pos hx hz).1,ho,hs,paired_global hk one_pos one_pos hx tx hz
    (by norm_num) hp (by norm_num) (by rw [← hp]; exact hs) (Or.inr ⟨by norm_num,ho⟩)⟩

end LeanTheory.CRN.Design.Critical.Paired
