/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZScarceSensor

/-! # Diameter comparison for the lifted EnvZ equations

Rows 0 to 4 form a directed tree rooted at 0. Row 5 can copy from the
tree arbitrarily fast, even with a bounded perturbation of its last input.
-/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy

open Phase Sensor Filter Set
open scoped Topology

abbrev Row := Fin 6
abbrev Rows := Row → ℝ

def rank (i : Row) : ℕ := ![1,2,3,3,4,1] i
def depth (i j : Row) := rank i + rank j

def width (q : ℝ) (i j : Row) :=
  if i = 5 ∨ j = 5 then 1 else 1 - q ^ depth i j

theorem symmetric (q : ℝ) (i j : Row) : width q i j = width q j i := by
  simp only [width,depth,add_comm (rank i),or_comm (a := i = 5)]

variable {q U : ℝ} {i j : Row} {X : Rows}

theorem depths (i j : Row) : 1 ≤ depth i j ∧ depth i j ≤ 8 := by
  have h (l : Row) : 1 ≤ rank l ∧ rank l ≤ 4 := by
    fin_cases l <;> norm_num [rank]
  unfold depth
  obtain ⟨_,_⟩ := h i
  obtain ⟨_,_⟩ := h j
  omega

theorem widths (hq : 0 < q) (hu : q < 1) (i j : Row) :
    0 < width q i j ∧ width q i j ≤ 1 := by
  unfold width
  split
  · exact ⟨zero_lt_one,le_rfl⟩
  exact ⟨sub_pos.mpr (pow_lt_one₀ hq.le hu (Nat.ne_of_gt (depths i j).1)),
    sub_le_self _ (pow_pos hq _).le⟩

/-- Active oriented pair in a weighted diameter. -/
structure Face (q U : ℝ) (X : Rows) (i j : Row) : Prop where
  pos : 0 < U
  eq : X i - X j = width q i j * U
  all : ∀ a b, X a - X b ≤ width q a b * U

def saving (q : ℝ) (i j : Row) :=
  if i = 5 ∨ j = 5 then 0 else q ^ depth i j

theorem save_eq (q : ℝ) (i j : Row) : width q i j = 1 - saving q i j := by
  unfold width saving
  split <;> simp

theorem Face.rev (f : Face q U X i j) : Face q U (-X) j i := by
  refine ⟨f.pos,?_,?_⟩
  · rw [symmetric q j]
    simp only [Pi.neg_apply]
    linarith only [f.eq]
  intro a b
  rw [symmetric q a]
  simp only [Pi.neg_apply]
  linarith only [f.all b a]

theorem Face.bound (f : Face q U X i j) (hq : 0 < q) (hu : q < 1) (a b : Row) :
    |X a - X b| ≤ U := by
  have hh (u v) := (f.all u v).trans (mul_le_of_le_one_left f.pos.le (widths hq hu u v).2)
  rw [abs_le]
  constructor <;> linarith only [hh a b,hh b a]

theorem Face.weak (f : Face q U X i j) (hq : 0 < q) (hu : q < 1) (a : Row) :
    X a - X i ≤ saving q i j * U := by
  have he := f.eq
  rw [save_eq] at he
  linarith only [he,(abs_le.mp (f.bound hq hu a j)).2]

theorem Face.strong (f : Face q U X i j) (hq : 0 < q) (hu : q < 1)
    (hi : i ≠ 5) (hj : j ≠ 5) (a : Row) (ha : a ≠ 5) (hr : rank a < rank i) :
    X a - X i ≤ saving q i j * U - saving q i j * U / q := by
  have he := f.eq
  have hh := f.all a j
  simp only [width,saving,hi,hj,ha,or_self,↓reduceIte] at he hh ⊢
  have hp : q ^ depth i j * U / q ≤ q ^ depth a j * U := by
    rw [div_le_iff₀ hq,mul_right_comm,← pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq.le hu.le
      (show depth a j + 1 ≤ depth i j by unfold depth; omega)) f.pos.le
  linarith only [he,hh,hp]

theorem Face.fast (f : Face q U X i j) (hq : 0 < q) (hu : q < 1)
    (hi : i = 5) (hj : j ≠ 5) (a : Row) (ha : a ≠ 5) :
    X a - X i ≤ -(q ^ 8 * U) := by
  have he := f.eq
  have hh := f.all a j
  simp only [width,hi,hj,ha,or_self,true_or,↓reduceIte] at he hh
  rw [hi]
  linarith only [he,hh,mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hq.le hu.le (depths a j).2) f.pos.le]


/-- Copying dynamics with common translation and dilution omitted. D
is the displacement of the slow coordinate and z its chemical drift. -/
def flow (k : Fin 11 → ℝ) (g v D z : ℝ) (X : Rows) : Rows :=
  ![k 7 * (X 5 - X 0),
    k 1 * (X 2 - X 1) + k 2 * τ k * (X 3 - X 1) + k 1 * ratio k * (X 0 - X 1),
    k 0 * (X 1 - X 2) + k 8 * Growth.Y k * (X 4 - X 2),
    (k 3 + k 4) * (X 1 - X 3),
    (k 9 + k 10) * (X 2 - X 4) + z,
    g * (X 3 - X 5) + v * (X 4 - X 5 - D) + k 6 * (X 0 - X 5)]

def load (k : Fin 11 → ℝ) :=
  k 7 + (k 1 + k 2 * τ k + k 1 * ratio k) + (k 0 + k 8 * Growth.Y k) +
    (k 3 + k 4) + (k 9 + k 10)

structure Budget (k : Fin 11 → ℝ) (q : ℝ) : Prop where
  pos : 0 < q
  small : q < 1
  z : q * (2 * load k + k 6) ≤ k 1 * ratio k
  a : q * (2 * load k + k 6) ≤ k 0
  t : q * (2 * load k + k 6) ≤ k 3 + k 4
  h : q * (2 * load k + k 6) ≤ k 9 + k 10

variable {k : Fin 11 → ℝ} {g v D z : ℝ}

def charge (k : Fin 11 → ℝ) (q U : ℝ) (i j : Row) :=
  if i = 5 then k 6 * (q ^ 8 * U) else
    if i = 0 then 0 else (2 * load k + k 6) * (saving q i j * U)

theorem high (hk : ∀ i, 0 < k i) (b : Budget k q) (f : Face q U X i j)
    (hne : i ≠ j) (hg : 0 ≤ g) (hv : 0 ≤ v) (hd : |D| ≤ q ^ 8 * U) (z : ℝ) :
    flow k g v D z X i ≤ load k * (saving q i j * U) + |z| - charge k q U i j := by
  have hq := b.pos
  have hu := b.small
  have hp := f.pos
  have hn : 0 ≤ saving q i j * U := by unfold saving; split <;> positivity
  have hw (a) := f.weak hq hu a
  have step (hi : i ≠ 5) (a : Row) (ha : a ≠ 5) (hr : rank a < rank i)
      (r : ℝ) (hr' : 0 < r) (hb : q * (2 * load k + k 6) ≤ r) :
      r * (X a - X i) ≤ r * (saving q i j * U) -
        (2 * load k + k 6) * (saving q i j * U) := by
    by_cases hj : j = 5
    · have he : saving q i j = 0 := by simp [saving,hj]
      have h := mul_le_mul_of_nonneg_left (hw a) hr'.le
      rw [he] at h ⊢
      linarith only [h]
    have h : (2 * load k + k 6) * (saving q i j * U) ≤ r * (saving q i j * U / q) := by
      rw [← mul_div_assoc,le_div_iff₀ hq]
      linarith only [mul_le_mul_of_nonneg_right hb hn]
    exact (mul_le_mul_of_nonneg_left (f.strong hq hu hi hj a ha hr) hr'.le).trans
      (by rw [mul_sub]; exact sub_le_sub_left h _)
  obtain ⟨hα,ht,_,_⟩ := coeff hk
  have h₀ := hk 7
  have h₁ := add_pos (add_pos (hk 1) (mul_pos (hk 2) ht)) (mul_pos (hk 1) hα)
  have h₂ := add_pos (hk 0) (mul_pos (hk 8) (Growth.Y_pos hk))
  have h₃ := add_pos (hk 3) (hk 4)
  have h₄ := add_pos (hk 9) (hk 10)
  have bound (r : ℝ) (hr : r ≤ load k) := mul_le_mul_of_nonneg_right hr hn
  by_cases hi : i = 5
  · have hj : j ≠ 5 := by rw [← hi]; exact Ne.symm hne
    have ha (a) (h : a ≠ 5) := f.fast hq hu hi hj a h
    have he := mul_le_mul_of_nonneg_left (ha 0 (by norm_num)) (hk 6).le
    have hh := mul_le_mul_of_nonneg_left (ha 3 (by norm_num)) hg
    have hl := mul_le_mul_of_nonneg_left (ha 4 (by norm_num)) hv
    rw [hi] at he hh hl ⊢
    norm_num [flow,charge,saving]
    linarith only [he,hh,hl,mul_le_mul_of_nonneg_left (abs_le.mp hd).1 hv,
      mul_nonneg hg (mul_pos (pow_pos hq 8) hp).le,abs_nonneg z]
  fin_cases i
  · have hh := bound (k 7) (by unfold load; linarith)
    norm_num [flow,charge]
    linarith! only [hh,mul_le_mul_of_nonneg_left (hw 5) h₀.le,abs_nonneg z]
  · have hh := bound _ (show k 1 + k 2 * τ k + k 1 * ratio k ≤ load k by unfold load; linarith)
    have he := step hi 0 (by norm_num) (by norm_num [rank]) _ (mul_pos (hk 1) hα) b.z
    norm_num [flow,charge]
    linarith! only [hh,he,mul_le_mul_of_nonneg_left (hw 2) (hk 1).le,
      mul_le_mul_of_nonneg_left (hw 3) (mul_pos (hk 2) ht).le,abs_nonneg z]
  · have hh := bound _ (show k 0 + k 8 * Growth.Y k ≤ load k by unfold load; linarith)
    have he := step hi 1 (by norm_num) (by norm_num [rank]) _ (hk 0) b.a
    norm_num [flow,charge]
    linarith! only [hh,he,mul_le_mul_of_nonneg_left (hw 4)
      (mul_pos (hk 8) (Growth.Y_pos hk)).le,abs_nonneg z]
  · have hh := bound _ (show k 3 + k 4 ≤ load k by unfold load; linarith)
    have he := step hi 1 (by norm_num) (by norm_num [rank]) _ h₃ b.t
    norm_num [flow,charge]
    linarith! only [hh,he,abs_nonneg z]
  · have hh := bound _ (show k 9 + k 10 ≤ load k by unfold load; linarith)
    have he := step hi 2 (by norm_num) (by norm_num [rank]) _ h₄ b.h
    norm_num [flow,charge]
    linarith! only [hh,he,le_abs_self z]
  · contradiction


theorem load_pos (hk : ∀ i, 0 < k i) : 0 < load k := by
  obtain ⟨hα,ht,_,_⟩ := coeff hk
  exact add_pos (add_pos (add_pos (add_pos (hk 7)
    (add_pos (add_pos (hk 1) (mul_pos (hk 2) ht)) (mul_pos (hk 1) hα)))
    (add_pos (hk 0) (mul_pos (hk 8) (Growth.Y_pos hk))))
    (add_pos (hk 3) (hk 4))) (add_pos (hk 9) (hk 10))

theorem contract (hk : ∀ i, 0 < k i) (b : Budget k q) (f : Face q U X i j)
    (hne : i ≠ j) (hg : 0 ≤ g) (hv : 0 ≤ v) (hd : |D| ≤ q ^ 8 * U) (z : ℝ) :
    flow k g v D z X i - flow k g v D z X j ≤ 2 * |z| - k 6 * (q ^ 8 * U) := by
  have h₁ := high hk b f hne hg hv hd z
  have h₂ := high hk b f.rev hne.symm hg hv (D := -D) (by rwa [abs_neg]) (-z)
  have he : flow k g v (-D) (-z) (-X) j = -flow k g v D z X j := by
    fin_cases j <;> norm_num [flow] <;> ring
  rw [he,abs_neg] at h₂
  have hq := b.pos
  have hp := f.pos
  by_cases hi : i = 5
  · have hj : j ≠ 5 := hi ▸ hne.symm
    simp [charge,saving,hi,hj] at h₁ h₂
    rw [hi]
    linarith
  by_cases hj : j = 5
  · simp [charge,saving,hi,hj] at h₁ h₂
    rw [hj]
    linarith
  have hs : saving q j i = saving q i j := by simp [saving,hi,hj,depth,add_comm]
  have hlow : q ^ 8 * U ≤ saving q i j * U := by
    simp only [saving,hi,hj,or_self,↓reduceIte]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq.le b.small.le
      (depths i j).2) hp.le
  have h₃ := mul_le_mul_of_nonneg_left hlow (hk 6).le
  have hn : 0 ≤ (2 * load k + k 6) * (saving q i j * U) := by
    have hh := load_pos hk
    have hh' := hk 6
    exact mul_nonneg (by positivity) (le_trans (by positivity) hlow)
  by_cases h : i = 0
  · have h' : j ≠ 0 := h ▸ hne.symm
    simp only [charge,show (0 : Row) ≠ 5 by norm_num,hj,h',h,↓reduceIte] at h₁ h₂
    rw [h] at h₃ hs
    rw [hs] at h₂
    rw [h]
    linarith only [h₁,h₂,h₃]
  simp only [charge,hi,hj,h,↓reduceIte,hs] at h₁ h₂
  split at h₂ <;> linarith only [h₁,h₂,h₃,hn]

def fraction (k : Fin 11 → ℝ) :=
  min (1 / 2) (min (k 1 * ratio k) (min (k 0) (min (k 3 + k 4) (k 9 + k 10))) /
    (2 * load k + k 6))

theorem budget (hk : ∀ i, 0 < k i) : Budget k (fraction k) := by
  have h := load_pos hk
  have h₀ := hk 0
  have h₁ := hk 1
  have h₃ := hk 3
  have h₄ := hk 4
  have h₆ := hk 6
  have h₉ := hk 9
  have h₁₀ := hk 10
  have hr := (coeff hk).1
  have he : fraction k * (2 * load k + k 6) ≤
      min (k 1 * ratio k) (min (k 0) (min (k 3 + k 4) (k 9 + k 10))) :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  simp only [le_min_iff] at he
  exact ⟨by unfold fraction; positivity,
    lt_of_le_of_lt (min_le_left _ _) (by norm_num),he.1,he.2.1,he.2.2.1,he.2.2.2⟩

end LeanTheory.CRN.Design.Critical.Copy
