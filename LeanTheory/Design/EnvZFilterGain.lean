/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZFilterRows

/-! # Feedback through the free EnvZ concentrations -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Filters

open Phase Sensor Copy.Center Set Filter

variable {k : Fin 11 → ℝ} {m E R : ℝ} {S : Set State} {y : State} {M : Index → ℝ}

def flux (k : Fin 11 → ℝ) (M : Index → ℝ) := k 7 * M 5 + k 10 * M 6

def amp (k : Fin 11 → ℝ) := 1 + 2 * k 0 / k 10
def tGain (k : Fin 11 → ℝ) := amp k / k 4
def zGain (k : Fin 11 → ℝ) := (k 3 * tGain k + amp k) / k 2
def xGain (k : Fin 11 → ℝ) := k 1 * zGain k / k 0 + 1 / k 10
def pGain (k : Fin 11 → ℝ) := xGain k + zGain k + tGain k + 1 / k 7
def aGain (k : Fin 11 → ℝ) := xGain k + 1 / k 10

theorem gain_pos (hk : ∀ i, 0 < k i) : 0 < pGain k ∧ 0 < aGain k := by
  have h₀ := hk 0
  have h₁ := hk 1
  have h₂ := hk 2
  have h₃ := hk 3
  have h₄ := hk 4
  have h₇ := hk 7
  have h₁₀ := hk 10
  unfold pGain aGain xGain zGain tGain amp
  constructor <;> positivity

theorem sensor (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i)) :
    M 0 + M 1 + M 2 + M 5 ≤ pGain k * flux k M ∧
    M 0 + M 6 ≤ aGain k * flux k M := by
  obtain ⟨h₀,h₁,h₂,_⟩ := slow hk hm hy hS h
  have hp (i) := mul_nonneg hm.le (h i).pos
  have hv : M 5 ≤ 1 / k 7 * flux k M := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (hk 7),flux]
    linarith only [mul_nonneg (hk 10).le (h 6).pos]
  have hw : M 6 ≤ 1 / k 10 * flux k M := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (hk 10),flux]
    linarith only [mul_nonneg (hk 7).le (h 5).pos]
  have hc : 2 * k 0 * M 6 + k 7 * M 5 ≤ amp k * flux k M := by
    rw [amp,add_mul,div_mul_eq_mul_div,flux]
    unfold flux at hw
    rw [div_mul_eq_mul_div,one_mul] at hw
    rw [mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_left hw (hk 0).le,mul_nonneg (hk 10).le (h 6).pos]
  have hz : k 2 * M 1 ≤ k 3 * M 2 + amp k * flux k M := by
    linarith only [h₀,h₁,hc,hp 0,hp 1]
  have ht : M 2 ≤ tGain k * flux k M := by
    rw [tGain,div_mul_eq_mul_div,le_div_iff₀ (hk 4)]
    linarith only [hz,h₂,hp 2]
  have hb : M 1 ≤ zGain k * flux k M := by
    rw [zGain,div_mul_eq_mul_div,le_div_iff₀ (hk 2)]
    linarith only [hz,mul_le_mul_of_nonneg_left ht (hk 3).le]
  have ha : M 0 ≤ xGain k * flux k M := by
    rw [xGain,add_mul,div_mul_eq_mul_div,← sub_le_iff_le_add,le_div_iff₀ (hk 0)]
    linarith only [h₀,hp 0,mul_le_mul_of_nonneg_left hb (hk 1).le,
      mul_le_mul_of_nonneg_left hw (hk 0).le]
  unfold pGain aGain
  constructor <;> linarith only [ha,hb,ht,hv,hw]

theorem free (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i)) (x) (hx : x ∈ S) :
    |x 3 - y 3| ≤ pGain k * flux k M ∧ |x 0 - y 0| ≤ aGain k * flux k M := by
  have ht := equilibrium_totals hm y hy.2
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals x hx) 0
  have he' : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun ht 0
  obtain ⟨hp,ha⟩ := sensor hk hm hy hS h
  have hb (i) := abs_le.mp ((h i).bound x hx)
  have h₀ := hb 0
  have h₁ := hb 1
  have h₂ := hb 2
  have h₅ := hb 5
  have h₆ := hb 6
  norm_num [obs,read] at h₀ h₁ h₂ h₅ h₆
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith only [h₀,h₁,h₂,h₅,h₆,he,he',hp,ha]


def transfer (k : Fin 11 → ℝ) (m : ℝ) (y : State) :=
  k 5 * y 3 + k 6 + k 7 + m

def removal (k : Fin 11 → ℝ) (m : ℝ) (y : State) :=
  k 8 * y 0 + k 9 + k 10 + m

def feedback (k : Fin 11 → ℝ) (m : ℝ) (y : State) :=
  k 7 * k 5 / transfer k m y * pGain k + k 10 * k 8 / removal k m y * aGain k

private theorem quarter {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) : 4 * (c * a) ≤ (a + b + c + d) ^ 2 := by
  have h : a + c ≤ a + b + c + d := by linarith
  linarith only [pow_le_pow_left₀ (add_pos ha hc).le h 2,sq_nonneg (a-c)]

private theorem error {a b L r z G F : ℝ} (ha : 0 < a) (hb : 0 < b) (hl : 0 < L)
    (hr : 0 ≤ r) (hu : r ≤ R) (hz : |z| ≤ G * F) :
    |a * b * r * z| ≤ L * (a * b / L * G * R * F) := by
  rw [abs_mul,abs_of_nonneg (mul_nonneg (mul_pos ha hb).le hr)]
  have h := mul_le_mul (mul_le_mul_of_nonneg_left hu (mul_pos ha hb).le) hz (abs_nonneg z)
    (mul_nonneg (mul_pos ha hb).le (hr.trans hu))
  rw [← mul_assoc L,← mul_assoc L,← mul_assoc L,mul_div_cancel₀ _ hl.ne']
  linarith only [h]

theorem test (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (htest : 4 * (feedback k m y * R) < 1) : Attractor k m E R y := by
  intro S hS _ z hz
  obtain ⟨M,h⟩ := peaks hS ⟨z,hz⟩ y
  have hp := mul_pos (hk 5) (hy.1 3)
  have ha := mul_pos (hk 8) (hy.1 0)
  have hL : 0 < transfer k m y := add_pos (add_pos (add_pos hp (hk 6)) (hk 7)) hm
  have hK : 0 < removal k m y := add_pos (add_pos (add_pos ha (hk 9)) (hk 10)) hm
  have hv := scaled (h 5) (-k 7)
  have hw := scaled (h 6) (k 10)
  rw [abs_neg,abs_of_pos (hk 7)] at hv
  rw [abs_of_pos (hk 10)] at hw
  let B := k 7 * k 5 / transfer k m y * pGain k * R * flux k M
  let C := k 10 * k 8 / removal k m y * aGain k * R * flux k M
  have bounds (x) (hx : x ∈ S) : x 4 ≤ R ∧ x 6 ≤ R := by
    have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
    have hn := hS.nonneg x hx
    constructor <;> linarith only [ht,hn 4,hn 5,hn 6,hn 7]
  have hzero : M 4 = 0 ∧ k 7 * M 5 = 0 ∧ k 10 * M 6 = 0 := by
    apply collapse (B := B) (C := C) (paired hS y 4 5 (-k 7)) (paired hS y 4 6 (k 10))
      (h 4) hv hw hm hL hK (mul_pos (hk 7) hp).le (mul_pos (hk 10) ha).le
      (quarter hp (hk 6) (hk 7) hm) (quarter ha (hk 9) (hk 10) hm) _ _ _ htest
    · unfold B C feedback flux
      exact le_of_eq (by ring)
    · intro x hx
      rw [equation hm hy hS x hx]
      norm_num [rhs]
      ring
    · intro x hx
      have he := error (hk 7) (hk 5) hL (hS.nonneg x hx 4) (bounds x hx).1
        (free hk hm hy hS h x hx).1
      rw [equation hm hy hS x hx]
      apply le_trans _ he
      apply le_of_eq
      rw [← abs_neg (k 7 * k 5 * x 4 * (x 3 - y 3))]
      congr 1
      norm_num [rhs,obs,read,transfer]
      ring
    · intro x hx
      have he := error (hk 10) (hk 8) hK (hS.nonneg x hx 6) (bounds x hx).2
        (free hk hm hy hS h x hx).2
      rw [equation hm hy hS x hx]
      apply le_trans _ he
      apply le_of_eq
      congr 1
      norm_num [rhs,obs,read,removal]
      ring
  obtain ⟨h₄,h₅,h₆⟩ := hzero
  have hf : flux k M = 0 := by rw [flux,h₅,h₆,add_zero]
  have hs := (sensor hk hm hy hS h).1
  rw [hf,mul_zero] at hs
  have hv' := (mul_eq_zero.mp h₆).resolve_left (hk 10).ne'
  apply identify hS (equilibrium_totals hm y hy.2) z hz
  intro i hi
  apply abs_nonpos_iff.mp
  apply ((h i).bound z hz).trans
  fin_cases i <;> norm_num at hi <;> norm_num <;>
    linarith only [hs,h₄,hv',(h 0).pos,(h 1).pos,(h 2).pos,(h 5).pos]

theorem filter_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hy : Growth.PositiveSteady k m E R y) (htest : 4 * (feedback k m y * R) < 1) :
    Global k m E R :=
  global_of_attractor hk hm hE hR y hy (test hk hm hy htest)

end LeanTheory.CRN.Design.Critical.Filters
