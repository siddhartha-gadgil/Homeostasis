/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZEdgeGain
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Data.Fin.VecNotation

/-! # Two simultaneous inputs to the six-state EnvZ chain -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

abbrev Spectrum := Fin 6 → ℂ

/-- Frequency-domain balance operator, including dilution in the real part of s. -/
def balance (k : Chain) (s : ℂ) : Spectrum →ₗ[ℂ] Spectrum where
  toFun v := ![(s + k.B + k.C) * v 0 - (k.A * v 1 + k.D * v 3 + k.J * v 5),
    (s + k.A + k.H) * v 1 - (k.B * v 0 + k.K * v 2),
    (s + k.K) * v 2 - k.H * v 1,
    (s + k.D + k.F) * v 3 - k.C * v 0,
    (s + k.g) * v 4 - (k.F * v 3 + k.I * v 5),
    (s + k.I + k.J) * v 5 - k.g * v 4]
  map_add' := by
    intro x y
    funext i
    fin_cases i <;> simp only [Pi.add_apply, Fin.isValue, Fin.reduceFinMk,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] <;> ring
  map_smul' := by
    intro a x
    funext i
    fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] <;>
      ring

variable {k : Chain} {s h p : ℂ} {v : Spectrum} {w : Fin 6 → ℝ}

/-- Sparse sources in the removal and phosphorylation equations. -/
theorem balance_rows : balance k s v = ![0,0,h,0,p,0] ↔ Rows k s v h p := by
  constructor
  · intro e
    constructor
    · exact sub_eq_zero.mp (congrFun e 0)
    · exact sub_eq_zero.mp (congrFun e 1)
    · exact sub_eq_iff_eq_add'.mp (congrFun e 2)
    · exact sub_eq_zero.mp (congrFun e 3)
    · exact sub_eq_iff_eq_add'.mp (congrFun e 4)
    · exact sub_eq_zero.mp (congrFun e 5)
  · intro e
    funext i
    fin_cases i
    · exact sub_eq_zero.mpr e.free
    · exact sub_eq_zero.mpr e.adp
    · exact sub_eq_iff_eq_add'.mpr e.removal
    · exact sub_eq_zero.mpr e.atp
    · exact sub_eq_iff_eq_add'.mpr e.phospho
    · exact sub_eq_zero.mpr e.transfer

/-- Existence of a response follows from the single-column estimate
at zero input and finite dimensionality. -/
theorem solve (hr : 0 ≤ s.re) (hi : 0 ≤ s.im) (hs : s ≠ 0)
    (hw : Weights k s.re w) (a b : ℂ) : ∃ x, Rows k s x a b := by
  have hinj : Function.Injective (balance k s) := by
    intro x y he
    have h : Rows k s (x - y) 0 0 := by
      rw [← balance_rows,map_sub,he,sub_self]
      funext i
      fin_cases i <;> rfl
    have hc := column (v := x - y) (u := 0) (j := 2) hr hi hs hw
      (.inl ⟨rfl, by simpa using h⟩)
    funext i
    simpa [sub_eq_zero] using hc i
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective hinj ![0,0,a,0,b,0]
  exact ⟨x,balance_rows.mp hx⟩

/-- Bound the combined signal without taking separate maxima over frequencies. -/
theorem driven_gain {a b u : ℂ} (hr : 0 ≤ s.re) (hi : 0 ≤ s.im) (hs : s ≠ 0)
    (hw : Weights k s.re w) (hu : (k.K : ℂ) * w 2 * u = k.H * w 1 * a)
    (hv : Rows k s v (s * (w 2 * u)) (s * (w 4 * b))) :
    ∃ x y : Spectrum, v = x + y ∧
      (∀ i, ‖x i - (if i = 2 then (w i : ℂ) * u else 0)‖ ≤ 1.011 * ‖a‖ * w i) ∧
      (∀ i, ‖y i - (if i = 4 then (w i : ℂ) * b else 0)‖ ≤ 1.011 * ‖b‖ * w i) := by
  obtain ⟨x,hx⟩ := solve hr hi hs hw (s * (w 2 * u)) 0
  have hy : Rows k s (v - x) 0 (s * (w 4 * b)) := by
    rw [← balance_rows,map_sub,balance_rows.mpr hv,balance_rows.mpr hx]
    funext i
    fin_cases i <;> simp
  exact ⟨x,v-x,(add_sub_cancel _ _).symm.trans (by abel),
    edge_column hr hi hs hw hx hu,column hr hi hs hw (.inr ⟨rfl,hy⟩)⟩


/-- At zero dilution the row inequalities are necessarily equalities. -/
theorem stationary_weights (hw : Weights k 0 w) :
    Rows k 0 (fun i => w i) 0 0 := by
  have e₀ := hw.free
  have e₁ := hw.adp
  have e₂ := hw.removal
  have e₃ := hw.atp
  have e₄ := hw.phospho
  have e₅ := hw.transfer
  constructor <;> norm_cast <;> linarith

/-- At zero frequency the homogeneous solutions are scalar multiples
of the equilibrium weights. -/
theorem proportional (hw : Weights k 0 w) (hv : Rows k 0 v 0 0) :
    ∃ c : ℂ, ∀ i, v i = c * w i := by
  let c := v 2 / (w 2 : ℂ)
  let f : Spectrum := fun i => w i
  have hz : Rows k 0 (v - c • f) 0 0 := by
    rw [← balance_rows,map_sub,map_smul,balance_rows.mpr hv]
    have h : balance k 0 f = ![0,0,0,0,0,0] := balance_rows.mpr (stationary_weights hw)
    rw [h]
    funext i
    fin_cases i <;> simp
  have h₂ : (v - c • f) 2 = 0 :=
    sub_eq_zero.mpr (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hw.pos 2).ne')).symm
  have hm := maximum (s := 0) (by simp) hw hz 0 (fun h => (h rfl).elim)
    (fun h => (h rfl).elim) (.inl (by rw [h₂]; simp))
  refine ⟨c,fun i => ?_⟩
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [zero_mul] using hm i) :
    (v - c • f) i = 0)

/-- Total amplitude of all six states. -/
def mass (x : Spectrum) : ℂ := x 0 + x 1 + x 2 + x 3 + x 4 + x 5

/-- Projection onto the equilibrium direction at zero frequency. -/
theorem static_gain {a b : ℂ} (hw : Weights k 0 w) (hv : Rows k 0 v 0 0)
    (hm : mass v = w 2 * a + w 4 * b) :
    ∃ x y : Spectrum, v = x + y ∧
      (∀ i, ‖x i - (if i = 2 then (w i : ℂ) * a else 0)‖ ≤ 1.011 * ‖a‖ * w i) ∧
      (∀ i, ‖y i - (if i = 4 then (w i : ℂ) * b else 0)‖ ≤ 1.011 * ‖b‖ * w i) := by
  let E := w 0 + w 1 + w 2 + w 3 + w 4 + w 5
  have he : 0 < E := by
    unfold E
    linarith [hw.pos 0,hw.pos 1,hw.pos 2,hw.pos 3,hw.pos 4,hw.pos 5]
  let f := fun (j : Fin 6) (u : ℂ) (i : Fin 6) => ((w j / E : ℝ) : ℂ) * u * w i
  have bound (j : Fin 6) (u : ℂ) (hj : w j ≤ E) (i : Fin 6) :
      ‖f j u i - (if i = j then (w i : ℂ) * u else 0)‖ ≤ 1.011 * ‖u‖ * w i := by
    have h₀ := div_nonneg (hw.pos j).le he.le
    have h₁ := (div_le_one he).mpr hj
    let r : ℝ := if i = j then w j / E - 1 else w j / E
    have hr : |r| ≤ 1.011 := by
      unfold r
      split <;> rw [abs_le] <;> constructor <;> linarith
    rw [show f j u i - (if i = j then (w i : ℂ) * u else 0) = (r : ℂ) * u * w i by
      unfold r f
      split <;> push_cast <;> ring]
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_pos (hw.pos i)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (norm_nonneg _)) (hw.pos i).le
  have h₂ : w 2 ≤ E := by unfold E; linarith [hw.pos 0,hw.pos 1,hw.pos 3,hw.pos 4,hw.pos 5]
  have h₄ : w 4 ≤ E := by unfold E; linarith [hw.pos 0,hw.pos 1,hw.pos 2,hw.pos 3,hw.pos 5]
  refine ⟨f 2 a,f 4 b,?_,bound 2 a h₂,bound 4 b h₄⟩
  obtain ⟨c,hc⟩ := proportional hw hv
  have eq : c * (E : ℂ) = w 2 * a + w 4 * b := by
    unfold mass at hm
    simp only [hc] at hm
    unfold E
    push_cast
    linear_combination hm
  funext i
  rw [hc,Pi.add_apply]
  unfold f
  push_cast
  have he' := Complex.ofReal_ne_zero.mpr he.ne'
  field_simp
  linear_combination (w i : ℂ) * eq


open scoped ComplexConjugate

/-- Two-column estimate for every frequency, including the static mode
where the conserved mass fixes the projection. -/
theorem frequency_gain {a b u : ℂ} (hr : 0 ≤ s.re) (hw : Weights k s.re w)
    (hu : (k.K : ℂ) * w 2 * u = k.H * w 1 * a)
    (hv : Rows k s v (s * (w 2 * u)) (s * (w 4 * b)))
    (hm : mass v = w 2 * u + w 4 * b) :
    ∃ x y : Spectrum, v = x + y ∧
      (∀ i, ‖x i - (if i = 2 then (w i : ℂ) * u else 0)‖ ≤ 1.011 * ‖a‖ * w i) ∧
      (∀ i, ‖y i - (if i = 4 then (w i : ℂ) * b else 0)‖ ≤ 1.011 * ‖b‖ * w i) := by
  by_cases hs : s = 0
  · subst s
    simp only [zero_mul] at hv
    have hle : ‖u‖ ≤ ‖a‖ := by
      have eq := congrArg norm hu
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos k.hK,
        abs_of_pos k.hH,abs_of_pos (hw.pos 2),abs_of_pos (hw.pos 1)] at eq
      have hh := hw.removal
      rw [Complex.zero_re,zero_add] at hh
      apply le_of_mul_le_mul_left _ (mul_pos k.hK (hw.pos 2))
      rw [eq]
      exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)
    obtain ⟨x,y,e,hx,hy⟩ := static_gain hw hv hm
    refine ⟨x,y,e,fun i => (hx i).trans ?_,hy⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num)) (hw.pos i).le
  rcases le_total 0 s.im with hi | hi
  · exact driven_gain hr hi hs hw hu hv
  have hc : Rows k (conj s) (fun i => conj (v i))
      (conj s * (w 2 * conj u)) (conj s * (w 4 * conj b)) := by
    constructor
    · simpa using congrArg (conj : ℂ → ℂ) hv.free
    · simpa using congrArg (conj : ℂ → ℂ) hv.adp
    · simpa using congrArg (conj : ℂ → ℂ) hv.removal
    · simpa using congrArg (conj : ℂ → ℂ) hv.atp
    · simpa using congrArg (conj : ℂ → ℂ) hv.phospho
    · simpa using congrArg (conj : ℂ → ℂ) hv.transfer
  obtain ⟨x,y,e,hx,hy⟩ := driven_gain (s := conj s) hr (by simpa using hi)
    (by simpa using hs) hw (a := conj a) (by simpa using congrArg (conj : ℂ → ℂ) hu) hc
  refine ⟨fun i => conj (x i),fun i => conj (y i),?_,?_,?_⟩
  · funext i
    simpa using congrArg (conj : ℂ → ℂ) (congrFun e i)
  · intro i
    rw [← Complex.norm_conj]
    simpa [apply_ite] using hx i
  · intro i
    rw [← Complex.norm_conj]
    simpa [apply_ite] using hy i

/-- Frequency equations for physical sensor deviations. The two inputs
enter as opposite signed fluxes on the removal and transfer edges. -/
structure Driven (k : Chain) (s : ℂ) (w : Fin 6 → ℝ) (d : Spectrum) (a b : ℂ) : Prop where
  free : (s + k.B + k.C) * d 0 = k.A * d 1 + k.D * d 3 + k.J * d 5
  adp : (s + k.A + k.H) * d 1 = k.B * d 0 + k.K * d 2 - k.H * w 1 * a
  removal : (s + k.K) * d 2 = k.H * d 1 + k.H * w 1 * a
  atp : (s + k.D + k.F) * d 3 = k.C * d 0
  phospho : (s + k.g) * d 4 = k.F * d 3 + k.I * d 5 + k.g * w 4 * b
  transfer : (s + k.I + k.J) * d 5 = k.g * d 4 - k.g * w 4 * b
  total : mass d = 0

/-- Exact decomposition into two responses, each bounded by its own input.
The decomposition allows the two inputs to have different spectra. -/
theorem sensor_gain {d : Spectrum} {a b : ℂ} (hr : 0 ≤ s.re) (hw : Weights k s.re w)
    (hd : Driven k s w d a b) :
    ∃ x y : Spectrum, d = x + y ∧
      (∀ i, ‖x i‖ ≤ 1.011 * ‖a‖ * w i) ∧ (∀ i, ‖y i‖ ≤ 1.011 * ‖b‖ * w i) := by
  let r := (k.H : ℂ) * w 1 * a / (k.K * w 2)
  have er : (k.K : ℂ) * w 2 * r = k.H * w 1 * a :=
    mul_div_cancel₀ _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr k.hK.ne')
      (Complex.ofReal_ne_zero.mpr (hw.pos 2).ne'))
  let A : Spectrum := fun i => if i = 2 then (w i : ℂ) * r else 0
  let B : Spectrum := fun i => if i = 4 then (w i : ℂ) * b else 0
  let u := A + B - d
  have hv : Rows k s u (s * (w 2 * r)) (s * (w 4 * b)) := by
    constructor <;> norm_num [u,A,B]
    · linear_combination -hd.free
    · linear_combination -hd.adp - er
    · linear_combination -hd.removal + er
    · linear_combination hd.atp
    · linear_combination -hd.phospho
    · linear_combination -hd.transfer
  have hm : mass u = w 2 * r + w 4 * b := by
    norm_num [mass,u,A,B]
    have he := hd.total
    unfold mass at he
    linear_combination -he
  obtain ⟨x,y,he,hx,hy⟩ := frequency_gain hr hw er hv hm
  refine ⟨A-x,B-y,?_,?_,?_⟩
  · change A + B - d = x + y at he
    rw [show d = A + B - (x + y) by rw [← he]; abel]
    abel
  · intro i
    rw [Pi.sub_apply,norm_sub_rev]
    exact hx i
  · intro i
    rw [Pi.sub_apply,norm_sub_rev]
    exact hy i

end LeanTheory.CRN.Design.Sensor
