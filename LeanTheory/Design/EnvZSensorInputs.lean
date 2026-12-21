/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZSensorGain
public import LeanTheory.Design.EnvZFlow

/-! # Exact sensor inputs in the balanced-growth system -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

/-- Coordinate order of the sensor chain inside the full mass-action state. -/
def index : Fin 6 → Fin 8 := ![1, 0, 7, 2, 3, 5]

/-- Freezing the regulator substrates at the reference concentrations. -/
def freeze (k : Fin 11 → ℝ) (x : Fin 8 → ℝ) (hk : ∀ i, 0 < k i) (hx : ∀ i, 0 < x i) :
    Chain where
  A := k 0
  B := k 1
  C := k 2
  D := k 3
  F := k 4
  g := k 5 * x 4
  I := k 6
  J := k 7
  H := k 8 * x 6
  K := k 9 + k 10
  hA := hk 0
  hB := hk 1
  hC := hk 2
  hD := hk 3
  hF := hk 4
  hg := mul_pos (hk 5) (hx 4)
  hI := hk 6
  hJ := hk 7
  hH := mul_pos (hk 8) (hx 6)
  hK := add_pos (hk 9) (hk 10)

/-- The reference equilibrium supplies exactly the positive weights used
in the maximum argument. Dilution feeds only the free sensor row. -/
theorem frozen_weights (k : Fin 11 → ℝ) (m E R : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) :
    Weights (freeze k x hk hx.1) m (x ∘ index) := by
  have eq := hx.2
  unfold Growth.Steady at eq
  rw [envz_field] at eq
  constructor
  · exact fun i => hx.1 _
  all_goals
    simp only [freeze,Function.comp_apply,index,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val,Fin.isValue]
  all_goals
    have hh := eq 7
    have ha := eq 0
    have hz := eq 1
    have ht := eq 2
    have hp := eq 3
    have hc := eq 5
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue] at *
    linarith only [hh,ha,hz,ht,hp,hc,mul_nonneg hm he.le]

/-- Relative removal input with exit correction, in units of the
reference free phosphorylated regulator. -/
def inputH (k : Fin 11 → ℝ) (m : ℝ) (x y : Fin 8 → ℝ) : ℝ :=
  (1 + m / (k 9 + k 10)) * (y 0 / x 0) * (y 6 - x 6) / x 6

/-- Relative transfer input with the sign of the free regulator deficit. -/
def inputP (x y : Fin 8 → ℝ) : ℝ :=
  y 3 / x 3 * (x 4 - y 4) / x 4

/-- The two substrate-dependent flux differences after removing their
frozen linear parts. No linearization error is discarded. -/
theorem edge_inputs (k : Fin 11 → ℝ) (m E R : ℝ) (x y : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hx : Growth.PositiveSteady k m E R x) :
    (k 9 + k 10) * x 7 * inputH k m x y = k 8 * y 0 * (y 6 - x 6) ∧
    (k 5 * x 4) * x 3 * inputP x y = k 5 * y 3 * (x 4 - y 4) := by
  have h := hx.2 7
  simp [envz_field] at h
  have hn := (add_pos (hk 9) (hk 10)).ne'
  have ha := (hx.1 0).ne'
  have hp := (hx.1 3).ne'
  have hr := (hx.1 4).ne'
  have hy := (hx.1 6).ne'
  constructor
  · unfold inputH
    field_simp
    linear_combination -y 0 * (y 6 - x 6) * h
  · unfold inputP
    field_simp

/-- Time-domain equations for the sensor deviation d and its derivative q. -/
structure TimeRows (k : Chain) (m : ℝ) (w d q : Fin 6 → ℝ) (a b : ℝ) : Prop where
  free : q 0 + (m + k.B + k.C) * d 0 = k.A * d 1 + k.D * d 3 + k.J * d 5
  adp : q 1 + (m + k.A + k.H) * d 1 = k.B * d 0 + k.K * d 2 - k.K * w 2 * a
  removal : q 2 + (m + k.K) * d 2 = k.H * d 1 + k.K * w 2 * a
  atp : q 3 + (m + k.D + k.F) * d 3 = k.C * d 0
  phospho : q 4 + (m + k.g) * d 4 = k.F * d 3 + k.I * d 5 + k.g * w 4 * b
  transfer : q 5 + (m + k.I + k.J) * d 5 = k.g * d 4 - k.g * w 4 * b
  total : d 0 + d 1 + d 2 + d 3 + d 4 + d 5 = 0

/-- The six driven rows are exact on the prescribed sensor class. -/
theorem physical_rows (k : Fin 11 → ℝ) (m E R : ℝ) (x y : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hx : Growth.PositiveSteady k m E R x)
    (ht : envzCons y = envzCons x) :
    TimeRows (freeze k x hk hx.1) m (x ∘ index) ((y - x) ∘ index)
      (Phase.velocity k m E R y ∘ index) (inputH k m x y) (inputP x y) := by
  obtain ⟨h,p⟩ := edge_inputs k m E R x y hk hx
  have eq := hx.2
  unfold Growth.Steady at eq
  rw [envz_field] at eq
  have ht' : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = x 0 + x 1 + x 2 + x 3 + x 5 + x 7 :=
    congrFun ht 0
  constructor <;>
    simp only [Phase.velocity,envz_field,freeze,Function.comp_apply,index,Pi.sub_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue]
  · have e := eq 1
    norm_num at e
    linear_combination e
  · have e := eq 0
    norm_num at e
    linear_combination e + h
  · have e := eq 7
    norm_num at e
    linear_combination e - h
  · have e := eq 2
    norm_num at e
    linear_combination e
  · have e := eq 3
    norm_num at e
    linear_combination e - p
  · have e := eq 5
    norm_num at e
    linear_combination e + p
  · linear_combination ht'

end LeanTheory.CRN.Design.Sensor
