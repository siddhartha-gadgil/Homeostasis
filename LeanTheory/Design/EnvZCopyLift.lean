/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZCopyDiameter

/-! # A fixed critical lift for exact differences at arbitrary parameters -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy

open Phase Sensor Filter Set
open scoped Topology

variable {k : Fin 11 → ℝ} {m E R q U : ℝ}

def T (d : State) := d 3 + d 5
def Z (k : Fin 11 → ℝ) (d : State) := T d + (1 - τ k) * d 2
def A (k : Fin 11 → ℝ) (d : State) := Z k d - ratio k * (d 0 + d 7)
def H (k : Fin 11 → ℝ) (d : State) := A k d - β k * d 7
def D (k : Fin 11 → ℝ) (d : State) := Cut.total d + H k d

/-- The common translation of the six rows is fixed by setting row 0 to zero. -/
def lift (k : Fin 11 → ℝ) (d : State) : Rows := ![0,Z k d,A k d,T d,H k d,d 5]

/-- The sole nonlinear term outside the copying coefficients. -/
def feedback (k : Fin 11 → ℝ) (x y : State) :=
  -(k 8 * β k) * ((x 6 - Growth.Y k) * (x 0 - y 0) + y 0 * (x 6 - y 6))

theorem identities (hk : ∀ i, 0 < k i) :
    k 1 * ratio k = k 2 * (1 - τ k) ∧
    (k 3 + k 4) * (1 - τ k) = k 4 ∧
    k 8 * β k * Growth.Y k = k 0 * ratio k := by
  have h₁ := hk 1
  have h₂ := hk 2
  have h₃ := hk 3
  have h₄ := hk 4
  have h₈ := hk 8
  have h₉ := hk 9
  have h₁₀ := hk 10
  refine ⟨?_,?_,?_⟩
  · unfold ratio τ
    field_simp
    ring
  · unfold τ
    field_simp
    ring
  unfold β Growth.Y envzACRValue ratio
  field_simp

theorem lift_eq (hk : ∀ i, 0 < k i) (x y : State) (ht : envzCons (x - y) = 0) :
    let d := x-y
    let v := velocity k m E R x - velocity k m E R y
    let X := lift k d
    let z := feedback k x y
    let F := flow k (k 5 * x 4) (k 5 * y 3) (D k d) z X
    D k v = z - m * D k d ∧
    ∀ i, lift k v i = F i - k 7 * d 5 - m * X i := by
  intro d v X z F
  obtain ⟨ha,hf,hs⟩ := identities hk
  have he : d 0 + d 1 + d 2 + d 3 + d 5 + d 7 = 0 := congrFun ht 0
  have hr : d 4 + d 5 + d 6 + d 7 = 0 := congrFun ht 1
  have hT : T v = k 4 * d 2 - k 7 * d 5 - m * T d := by
    norm_num [T,v,d,velocity,envz_field]
    ring
  have hZ : Z k v = k 1 * ratio k * d 1 - k 7 * d 5 - m * Z k d := by
    have h₂ : v 2 = k 2 * d 1 - (k 3 + k 4) * d 2 - m * d 2 := by
      norm_num [v,d,velocity,envz_field]; ring
    rw [Z,hT,h₂,Z]
    linear_combination -d 1 * ha - d 2 * hf
  have hA : A k v = k 0 * ratio k * d 0 - k 7 * d 5 - m * A k d := by
    have h : v 0 + v 7 = k 1 * d 1 - k 0 * d 0 - m * (d 0 + d 7) := by
      norm_num [v,d,velocity,envz_field]; ring
    rw [A,hZ,h,A]
    ring
  have hH : H k v = (k 9 + k 10) * (A k d - H k d) + z - k 7 * d 5 - m * H k d := by
    rw [H,hA,H]
    unfold z feedback v d
    norm_num [velocity,envz_field]
    linear_combination -(x 0 - y 0) * hs
  have h₇ : (k 9 + k 10) * β k = k 10 :=
    mul_div_cancel₀ _ (add_pos (hk 9) (hk 10)).ne'
  constructor
  · have hu : Cut.total v = k 7 * d 5 - k 10 * d 7 - m * Cut.total d := by
      norm_num [Cut.total,v,d,velocity,envz_field]; ring
    rw [D,hu,hH,D,H]
    linear_combination d 7 * h₇
  intro i
  fin_cases i <;> norm_num [F,flow,X,lift]
  · rw [hZ]
    unfold A Z T
    linear_combination k 1 * ratio k * he - τ k * d 2 * ha
  · rw [hA]
    unfold H A
    linear_combination d 7 * hs
  · rw [hT,Z]
    linear_combination -d 2 * hf
  · exact hH
  · unfold T D Cut.total
    unfold v d
    unfold d at hr
    norm_num [velocity,envz_field] at hr ⊢
    linear_combination k 5 * y 3 * hr


theorem zero (hk : ∀ i, 0 < k i) (d : State) (ht : envzCons d = 0)
    (hl : ∀ i j, lift k d i = lift k d j) (hd : D k d = 0) : d = 0 := by
  have he : d 0 + d 1 + d 2 + d 3 + d 5 + d 7 = 0 := congrFun ht 0
  have hr : d 4 + d 5 + d 6 + d 7 = 0 := congrFun ht 1
  have hZ : Z k d = 0 := hl 1 0
  have hA : A k d = 0 := hl 2 0
  have hT : T d = 0 := hl 3 0
  have hH : H k d = 0 := hl 4 0
  have h₅ : d 5 = 0 := hl 5 0
  obtain ⟨hα,_,hβ,_⟩ := coeff hk
  have hτ : 0 < 1 - τ k := pos_of_mul_pos_right
    (show 0 < (k 3 + k 4) * (1 - τ k) by rw [(identities hk).2.1]; exact hk 4)
    (add_pos (hk 3) (hk 4)).le
  have h₇ : d 7 = 0 := by simpa [H,hA,hβ.ne'] using hH
  have h₀ : d 0 = 0 := by simpa [A,hZ,h₇,hα.ne'] using hA
  have h₂ : d 2 = 0 := by simpa [Z,hT,hτ.ne'] using hZ
  rw [D,Cut.total,hH] at hd
  unfold T at hT
  funext i
  fin_cases i <;> simp <;> linarith only [hd,hT,he,hr,h₀,h₂,h₅,h₇]

def cost (k : Fin 11 → ℝ) (E B : ℝ) :=
  k 8 * β k * (B * (1 / ratio k + 1 / β k) + E * (2 + 1 / β k))

theorem error_bound (hk : ∀ i, 0 < k i) (b : Budget k q)
    {B : ℝ} {i j : Row} (x y : State) (hy : 0 ≤ y 0) (he : y 0 ≤ E)
    (hx : |x 6 - Growth.Y k| ≤ B) (f : Face q U (lift k (x - y)) i j)
    (hd : |D k (x - y)| ≤ q ^ 8 * U) :
    |feedback k x y| ≤ cost k E B * U := by
  let d := x-y
  obtain ⟨ha,_,hb,hk'⟩ := coeff hk
  have h₁ : |A k d - H k d| ≤ U := f.bound b.pos b.small 2 4
  rw [H,sub_sub_cancel,abs_mul,abs_of_pos hb] at h₁
  have h₇ : |d 7| ≤ 1 / β k * U := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hb,mul_comm]
    exact h₁
  have h₂ : |Z k d - A k d| ≤ U := f.bound b.pos b.small 1 2
  rw [A,sub_sub_cancel,abs_mul,abs_of_pos ha] at h₂
  have h₃ : |d 0 + d 7| ≤ 1 / ratio k * U := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ ha,mul_comm]
    exact h₂
  have h₀ : |d 0| ≤ (1 / ratio k + 1 / β k) * U := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp h₃).1,(abs_le.mp h₃).2,
      (abs_le.mp h₇).1,(abs_le.mp h₇).2]
  have hh : |H k d - 0| ≤ U := f.bound b.pos b.small 4 0
  have h : |D k d| ≤ U := hd.trans (mul_le_of_le_one_left f.pos.le
    (pow_le_one₀ b.pos.le b.small.le))
  rw [D,Cut.total] at h
  have h₆ : |d 6| ≤ (2 + 1 / β k) * U := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,
      (abs_le.mp h₇).1,(abs_le.mp h₇).2,(abs_le.mp hh).1,(abs_le.mp hh).2]
  rw [feedback,abs_mul,abs_neg,abs_of_pos hk',cost,mul_assoc (k 8 * β k)]
  apply mul_le_mul_of_nonneg_left _ hk'.le
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hy,add_mul,mul_assoc B,mul_assoc E]
  exact add_le_add (mul_le_mul hx h₀ (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul he h₆ (abs_nonneg _) (hy.trans he))

theorem derivatives {u : ℝ → State} {v : State} {t : ℝ} (k : Fin 11 → ℝ)
    (h : HasDerivAt u v t) :
    HasDerivAt (fun s => D k (u s)) (D k v) t ∧
      ∀ i, HasDerivAt (fun s => lift k (u s) i) (lift k v i) t := by
  have hn := hasDerivAt_pi.mp h
  have hT : HasDerivAt (fun s => T (u s)) (T v) t := (hn 3).add (hn 5)
  have hZ : HasDerivAt (fun s => Z k (u s)) (Z k v) t := hT.add ((hn 2).const_mul _)
  have hA : HasDerivAt (fun s => A k (u s)) (A k v) t :=
    hZ.sub (((hn 0).add (hn 7)).const_mul _)
  have hH : HasDerivAt (fun s => H k (u s)) (H k v) t := hA.sub ((hn 7).const_mul _)
  refine ⟨(Cut.total_deriv h).add hH,?_⟩
  intro i
  fin_cases i
  · exact hasDerivAt_const _ _
  · exact hZ
  · exact hA
  · exact hT
  · exact hH
  · exact hn 5

end LeanTheory.CRN.Design.Critical.Copy
