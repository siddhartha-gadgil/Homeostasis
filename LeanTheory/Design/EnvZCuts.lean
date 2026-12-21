/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZPoolDistance

/-! # A distance built from cuts of the EnvZ reaction graph

When free phosphorylated EnvZ and its transfer complex lie on opposite
sides, either direction of transfer binding decreases the cut level.
This allows arbitrarily large rates for this transition.
-/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical

open Phase Sensor Filter Set
open scoped Topology

/-- The two entries that do not contain sensor are ignored. -/
abbrev Cut := Fin 8 → Bool

namespace Cut

def bit (b : Bool) : ℝ := if b then 1 else 0

def mass (s : Cut) (x : State) :=
  bit (s 0) * x 0 + bit (s 1) * x 1 + bit (s 2) * x 2 + bit (s 3) * x 3 +
    bit (s 5) * x 5 + bit (s 7) * x 7

def mismatch (a b : Bool) : ℕ := if a = b then 0 else 1

def level (s : Cut) : ℕ :=
  if s 3 = s 5 then
    mismatch (s 0) (s 3) + mismatch (s 1) (s 3) +
      mismatch (s 2) (s 3) + mismatch (s 7) (s 3)
  else 5

def weight (q : ℝ) (s : Cut) := 2 - q ^ level s

def move (s : Cut) (i j : Fin 8) := Function.update s i (s j)

def edge (s : Cut) (d : State) (i j : Fin 8) := (bit (s j) - bit (s i)) * d i

theorem bound (s : Cut) : level s ≤ 5 := by
  have h (i) : mismatch (s i) (s 3) ≤ 1 := by unfold mismatch; split <;> norm_num
  unfold level
  split
  · have := h 0
    have := h 1
    have := h 2
    have := h 7
    omega
  · exact le_rfl

theorem split_level (s : Cut) (h : s 3 ≠ s 5) :
    level (move s 3 5) < level s ∧ level (move s 5 3) < level s := by
  have aux (z : Cut) (hz : z 3 = z 5) : level z < 5 := by
    have hu (i) : mismatch (z i) (z 5) ≤ 1 := by unfold mismatch; split <;> norm_num
    simp only [level,hz,↓reduceIte]
    have := hu 0
    have := hu 1
    have := hu 2
    have := hu 7
    omega
  rw [show level s = 5 by simp [level,h]]
  exact ⟨aux _ (by norm_num [move]),aux _ (by norm_num [move])⟩

theorem toward (s : Cut) (h : s 3 = s 5) (i j : Fin 8)
    (hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 7) (ha : s i ≠ s 3) (hb : s j = s 3) :
    level (move s i j) < level s := by
  rcases hi with rfl|rfl|rfl|rfl <;>
    norm_num [level,move,hb,← h,mismatch,ha]

theorem progress (s : Cut) (d : State)
    (ht : envzCons d = 0) (hp : mass s d ≠ 0) :
    level (move s 5 3) < level s ∨ level (move s 2 3) < level s ∨
    level (move s 1 2) < level s ∨ level (move s 0 1) < level s ∨
    level (move s 7 0) < level s := by
  by_cases h : s 3 = s 5
  swap
  · exact Or.inl (split_level s h).2
  right
  by_cases h₂ : s 2 = s 3
  swap
  · exact Or.inl (toward s h _ _ (by simp) h₂ rfl)
  right
  by_cases h₁ : s 1 = s 3
  swap
  · exact Or.inl (toward s h _ _ (by simp) h₁ h₂)
  right
  by_cases h₀ : s 0 = s 3
  swap
  · exact Or.inl (toward s h _ _ (by simp) h₀ h₁)
  by_cases h₇ : s 7 = s 3
  swap
  · exact Or.inr (toward s h _ _ (by simp) h₇ h₀)
  exfalso
  apply hp
  have he : d 0 + d 1 + d 2 + d 3 + d 5 + d 7 = 0 := congrFun ht 0
  rw [mass,h₀,h₁,h₂,← h,h₇]
  linear_combination bit (s 3) * he

theorem flip (s : Cut) (d : State) (i j : Fin 8) (hi : i ≠ 4) (hj : i ≠ 6) :
    mass (move s i j) d = mass s d + edge s d i j := by
  fin_cases i <;> first | contradiction | (norm_num [mass,move,edge,Function.update_apply]; ring)


variable {q U : ℝ} {s : Cut} {d : State}

theorem weights (hq : 0 < q) (hu : q ≤ 1) (s : Cut) : 1 ≤ weight q s ∧ weight q s ≤ 2 := by
  unfold weight
  constructor <;> linarith only [show q ^ level s ≤ 1 from pow_le_one₀ hq.le hu,
    pow_pos hq (level s)]

/-- An active cut at positive distance U. -/
structure Active (q U : ℝ) (s : Cut) (d : State) : Prop where
  pos : 0 < U
  hit : mass s d = U * weight q s
  all : ∀ t : Cut, |mass t d| ≤ U * weight q t

theorem Active.step (h : Active q U s d) (i j : Fin 8) (hi : i ≠ 4) (hj : i ≠ 6) :
    edge s d i j ≤ U * q ^ level s - U * q ^ level (move s i j) := by
  have ht := (le_abs_self _).trans (h.all (move s i j))
  rw [flip s d i j hi hj,h.hit] at ht
  unfold weight at ht
  linarith

theorem Active.drop (h : Active q U s d) (hq : 0 < q) (hu : q ≤ 1)
    (i j : Fin 8) (hi : i ≠ 4) (hj : i ≠ 6) (hl : level (move s i j) < level s) :
    edge s d i j ≤ U * q ^ level s - U * q ^ level s / q := by
  apply (h.step i j hi hj).trans
  apply sub_le_sub_left
  rw [div_le_iff₀ hq,mul_assoc,← pow_succ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le hu hl) h.pos.le

theorem Active.transfer (h : Active q U s d) (hq : 0 < q) (hu : q ≤ 1) :
    edge s d 3 5 ≤ 0 ∧ edge s d 5 3 ≤ 0 := by
  by_cases ha : s 3 = s 5
  · simp [edge,ha]
  have hb : U * q ^ level s - U * q ^ level s / q ≤ 0 := by
    apply sub_nonpos.mpr
    rw [le_div_iff₀ hq]
    exact mul_le_of_le_one_right (mul_nonneg h.pos.le (pow_pos hq _).le) hu
  exact ⟨(h.drop hq hu 3 5 (by norm_num) (by norm_num) (split_level s ha).1).trans hb,
    (h.drop hq hu 5 3 (by norm_num) (by norm_num) (split_level s ha).2).trans hb⟩

def load (k : Fin 11 → ℝ) (Y : ℝ) :=
  k 0 + k 1 + k 2 + k 3 + k 4 + k 6 + k 7 + k 8 * Y + (k 9 + k 10)

/-- The transition from p to c is outside the load budget. -/
def frozen (k : Fin 11 → ℝ) (x : State) (s : Cut) (d : State) :=
  k 0 * edge s d 0 1 + k 1 * edge s d 1 0 + k 2 * edge s d 1 2 +
  k 3 * edge s d 2 1 + k 4 * edge s d 2 3 + k 5 * x 4 * edge s d 3 5 +
  k 6 * edge s d 5 3 + k 7 * edge s d 5 1 + k 8 * x 6 * edge s d 0 7 +
  (k 9 + k 10) * edge s d 7 0

/-- Five transitions suffice to force a decrease at every nonconstant cut. -/
structure Budget (k : Fin 11 → ℝ) (Y q : ℝ) : Prop where
  pos : 0 < q
  small : q ≤ 1
  adp : q * (load k Y + 1) ≤ k 0
  atp : q * (load k Y + 1) ≤ k 2
  donor : q * (load k Y + 1) ≤ k 4
  transfer : q * (load k Y + 1) ≤ k 6
  release : q * (load k Y + 1) ≤ k 9 + k 10


variable {k : Fin 11 → ℝ} {Y : ℝ}

theorem contraction (hk : ∀ i, 0 < k i) (b : Budget k Y q)
    (x : State) (hx : ∀ i, 0 ≤ x i) (hy : x 6 ≤ Y)
    (ht : envzCons d = 0) (h : Active q U s d) :
    frozen k x s d ≤ -(q ^ 5 * U) := by
  let X := U * q ^ level s
  have hp : 0 < X := mul_pos h.pos (pow_pos b.pos _)
  have low : q ^ 5 * U ≤ X := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one b.pos.le b.small (bound s)) h.pos.le
  have weak (i j) (hi : i ≠ 4) (hj : i ≠ 6) : edge s d i j ≤ X :=
    (h.step i j hi hj).trans (sub_le_self _ (mul_pos h.pos (pow_pos b.pos _)).le)
  have strong (i j) (hi : i ≠ 4) (hj : i ≠ 6) (r : ℝ) (hr : 0 < r)
      (hb : q * (load k Y + 1) ≤ r) (hl : level (move s i j) < level s) :
      r * edge s d i j ≤ r * X - (load k Y + 1) * X := by
    have hu : (load k Y + 1) * X ≤ r * (X / q) := by
      rw [← mul_div_assoc,le_div_iff₀ b.pos]
      linarith only [mul_le_mul_of_nonneg_right hb hp.le]
    exact (mul_le_mul_of_nonneg_left (h.drop b.pos b.small i j hi hj hl) hr.le).trans
      (by rw [mul_sub]; exact sub_le_sub_left hu _)
  have a := mul_le_mul_of_nonneg_left (weak 0 1 (by norm_num) (by norm_num)) (hk 0).le
  have c := mul_le_mul_of_nonneg_left (weak 1 2 (by norm_num) (by norm_num)) (hk 2).le
  have f := mul_le_mul_of_nonneg_left (weak 2 3 (by norm_num) (by norm_num)) (hk 4).le
  have l := mul_le_mul_of_nonneg_left (weak 5 3 (by norm_num) (by norm_num)) (hk 6).le
  have o := mul_le_mul_of_nonneg_left (weak 7 0 (by norm_num) (by norm_num))
    (add_pos (hk 9) (hk 10)).le
  have rest : k 1 * edge s d 1 0 + k 3 * edge s d 2 1 + k 5 * x 4 * edge s d 3 5 +
      k 7 * edge s d 5 1 + k 8 * x 6 * edge s d 0 7 ≤
      (k 1 + k 3 + k 7 + k 8 * Y) * X := by
    linarith only [
      mul_le_mul_of_nonneg_left (weak 1 0 (by norm_num) (by norm_num)) (hk 1).le,
      mul_le_mul_of_nonneg_left (weak 2 1 (by norm_num) (by norm_num)) (hk 3).le,
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hk 5).le (hx 4)) (h.transfer b.pos b.small).1,
      mul_le_mul_of_nonneg_left (weak 5 1 (by norm_num) (by norm_num)) (hk 7).le,
      mul_le_mul_of_nonneg_left (weak 0 7 (by norm_num) (by norm_num))
        (mul_nonneg (hk 8).le (hx 6)),
      mul_le_mul_of_nonneg_right hy (mul_pos (hk 8) hp).le]
  have hw : 0 < weight q s := zero_lt_one.trans_le (weights b.pos b.small s).1
  have ne : mass s d ≠ 0 := h.hit ▸ (mul_pos h.pos hw).ne'
  unfold frozen
  unfold load at strong
  rcases progress s d ht ne with hl|hl|hl|hl|hl
  · linarith only [low,rest,a,c,f,o,strong 5 3 (by norm_num) (by norm_num) _ (hk 6) b.transfer hl]
  · linarith only [low,rest,a,c,l,o,strong 2 3 (by norm_num) (by norm_num) _ (hk 4) b.donor hl]
  · linarith only [low,rest,a,f,l,o,strong 1 2 (by norm_num) (by norm_num) _ (hk 2) b.atp hl]
  · linarith only [low,rest,c,f,l,o,strong 0 1 (by norm_num) (by norm_num) _ (hk 0) b.adp hl]
  linarith only [low,rest,a,c,f,l,strong 7 0 (by norm_num) (by norm_num) _
    (add_pos (hk 9) (hk 10)) b.release hl]


def total (x : State) := x 6 + x 7

theorem mass_deriv (s : Cut) {g : ℝ → State} {v : State} {t : ℝ} (h : HasDerivAt g v t) :
    HasDerivAt (fun z => mass s (g z)) (mass s v) t := by
  have hg := hasDerivAt_pi.mp h
  exact ((((((hg 0).const_mul (bit (s 0))).add ((hg 1).const_mul (bit (s 1)))).add
    ((hg 2).const_mul (bit (s 2)))).add ((hg 3).const_mul (bit (s 3)))).add
    ((hg 5).const_mul (bit (s 5)))).add ((hg 7).const_mul (bit (s 7)))

theorem total_deriv {g : ℝ → State} {v : State} {t : ℝ} (h : HasDerivAt g v t) :
    HasDerivAt (fun z => total (g z)) (total v) t :=
  (hasDerivAt_pi.mp h 6).add (hasDerivAt_pi.mp h 7)

theorem point (d : State) (i : Fin 8) (hi : i ≠ 4) (hj : i ≠ 6) :
    ∃ t : Cut, mass t d = d i := by
  refine ⟨fun j => if j = i then true else false,?_⟩
  fin_cases i <;> first | contradiction | norm_num [mass,bit]

theorem Active.entry (h : Active q U s d) (hq : 0 < q) (hu : q ≤ 1)
    (i : Fin 8) (hi : i ≠ 4) (hj : i ≠ 6) : |d i| ≤ 2 * U := by
  obtain ⟨t,ht⟩ := point d i hi hj
  rw [← ht]
  apply (h.all t).trans
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left (weights hq hu t).2 h.pos.le

theorem mass_sub (s : Cut) (x y : State) : mass s (x-y) = mass s x - mass s y := by
  simp [mass]
  ring

theorem total_sub (x y : State) : total (x-y) = total x - total y := by
  simp [total]
  ring

theorem binding (s : Cut) (i j : Fin 8) (a x D : ℝ) (ha : 0 ≤ a) (hx : |x| ≤ D) :
    (bit (s j) - bit (s i)) * a * x ≤ a * D := by
  have h := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 ha
  have h' := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 ha
  cases hi : s i <;> cases hj : s j <;> norm_num [bit] <;> linarith only [h,h']

variable {m E R : ℝ}

theorem displacement (hk : ∀ i, 0 < k i) (b : Budget k Y q)
    (x y : State) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hY : x 6 ≤ Y) (ht : envzCons (x - y) = 0) (h : Active q U s (x - y)) :
    let d := x-y
    let v := velocity k m E R x - velocity k m E R y
    mass s v + m * mass s d ≤ -(q ^ 5 * U) + P k y * (|total d| + 2 * U) ∧
    |total v + m * total d| ≤ 2 * (k 7 + k 10) * U := by
  intro d v
  have h₅ := h.entry b.pos b.small 5 (by norm_num) (by norm_num)
  have h₇ := h.entry b.pos b.small 7 (by norm_num) (by norm_num)
  change |d 5| ≤ _ at h₅
  change |d 7| ≤ _ at h₇
  have hr : d 4 + d 5 + d 6 + d 7 = 0 := congrFun ht 1
  have h₄ : |d 4| ≤ |total d| + 2 * U := by
    rw [abs_le]
    unfold total
    constructor <;> linarith only [hr,(abs_le.mp h₅).1,(abs_le.mp h₅).2,
      le_abs_self (d 6 + d 7),neg_le_abs (d 6 + d 7)]
  have h₆ : |d 6| ≤ |total d| + 2 * U := by
    rw [abs_le]
    unfold total
    constructor <;> linarith only [(abs_le.mp h₇).1,(abs_le.mp h₇).2,
      le_abs_self (d 6 + d 7),neg_le_abs (d 6 + d 7)]
  have he : mass s v + m * mass s d = frozen k x s d +
      (bit (s 5) - bit (s 3)) * (k 5 * y 3) * d 4 +
      (bit (s 7) - bit (s 0)) * (k 8 * y 0) * d 6 := by
    norm_num [mass,v,d,velocity,envz_field,frozen,edge]
    ring
  have hu : total v + m * total d = k 7 * d 5 - k 10 * d 7 := by
    norm_num [total,v,d,velocity,envz_field]
    ring
  rw [he,hu]
  constructor
  · unfold P
    rw [add_mul]
    exact (add_le_add (add_le_add (contraction hk b x hx hY ht h)
      (binding s 3 5 _ _ _ (mul_nonneg (hk 5).le (hy 3)) h₄))
      (binding s 0 7 _ _ _ (mul_nonneg (hk 8).le (hy 0)) h₆)).trans (by linarith)
  rw [abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left (abs_le.mp h₅).1 (hk 7).le,
    mul_le_mul_of_nonneg_left (abs_le.mp h₅).2 (hk 7).le,
    mul_le_mul_of_nonneg_left (abs_le.mp h₇).1 (hk 10).le,
    mul_le_mul_of_nonneg_left (abs_le.mp h₇).2 (hk 10).le]

end Cut
end LeanTheory.CRN.Design.Critical
