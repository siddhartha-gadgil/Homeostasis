/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-! # Frequency bound for the limiting EnvZ derivative equations

See notes/reasoning/2026-12-19-global-convergence/180_rare_phase.md, equation (3).
The argument groups rates before completing squares in the frequency variable.
-/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Phase

/-- Real part of the product with the conjugate of the second argument. -/
def pair (z q : ℂ) : ℝ := z.re * q.re + z.im * q.im

set_option maxHeartbeats 1600000 in
-- Normalize three degree-eight polynomial identities.
/-- Three simultaneous polynomial certificates. The grouped parameters are
l = C+D+F, h = CF, a = g+v+I+J, b = gJ and d = Jv. -/
theorem certificates (l h a b d ω : ℝ) (hl : 0 < l) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hlh : 0 ≤ l ^ 2 - 2 * h) (hw : 0 ≤ a ^ 2 - 2 * (b + d)) :
    let s := (ω : ℂ) * Complex.I
    let P := s * (s + l) + h
    let T := (s + a) * P + b * (s + l)
    let Q := s * T + d * P
    0 < pair Q Q + 2 * b * h * Q.re ∧ 0 ≤ pair T Q ∧ 0 ≤ pair (s * T) Q := by
  intro s P T Q
  let x := ω ^ 2
  let L := l ^ 2 - 2 * h
  let w := a ^ 2 - 2 * (b + d)
  have hx : 0 ≤ x := sq_nonneg _
  have hL : 0 ≤ L := hlh
  have hW : 0 ≤ w := hw
  constructor
  · have e : pair Q Q + 2 * b * h * Q.re =
        d ^ 2 * (x ^ 2 + L * x + h ^ 2) + 2 * b * d * h ^ 2 + 
        x * (w * h ^ 2 + (b ^ 2 + 2 * d * b) * L + 
        x * (h ^ 2 + b ^ 2 + w * L + 2 * d * b + x * (L + w + x))) := by
      simp [pair, Q, T, P, s, x, L, w]
      ring
    rw [e]
    positivity
  constructor
  · have e : pair T Q = d * (a * (x ^ 2 + L * x + h ^ 2) + b * l * h) := by
      simp [pair, Q, T, P, s, x, L]
      ring
    rw [e]
    positivity
  · have e : pair (s * T) Q = x * ((w + d) * h ^ 2 + b ^ 2 * l ^ 2 + 2 * b * a * l * h + 
        2 * b * h ^ 2 + d * b * (L + h) + 
        x * ((h - b) ^ 2 + (w + d) * L + d * b + x * (L + w + d + x))) := by
      simp [pair, Q, T, P, s, x, L, w]
      ring
    rw [e]
    positivity


/-- Convert the three certificates into a rate-independent lower bound. -/
theorem combine (s T Q : ℂ) (b h O r : ℝ) (ho : 0 ≤ O) (hr : 0 ≤ r)
    (hQ : 0 < pair Q Q + 2 * b * h * Q.re)
    (ht : 0 ≤ pair T Q) (hs : 0 ≤ pair (s * T) Q) :
    Q ≠ 0 ∧ 1 / 2 < ((Q + b * h + O * T + O * r * (s * T)) / Q).re := by
  have hn : Q ≠ 0 := by
    intro hz
    simp [hz, pair] at hQ
  refine ⟨hn, ?_⟩
  rw [Complex.div_re, ← add_div, lt_div_iff₀ (Complex.normSq_pos.mpr hn),
    Complex.normSq_apply]
  have h₁ := mul_nonneg ho ht
  have h₂ := mul_nonneg (mul_nonneg ho hr) hs
  simp only [pair, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at h₁ h₂ hQ ⊢
  linear_combination hQ / 2 + h₁ + h₂

/-- The limiting derivative transfer has real part strictly above one half
for every real frequency, including at zero inverse release rate. -/
theorem frequency (C D F g v U J O r ω : ℝ)
    (hc : 0 < C) (hd : 0 < D) (hf : 0 < F) (hg : 0 < g)
    (hv : 0 < v) (hu : 0 < U) (hj : 0 < J) (ho : 0 ≤ O) (hr : 0 ≤ r) :
    let s := (ω : ℂ) * Complex.I
    let l := C + D + F
    let P := s * (s + l) + ↑(C * F)
    let T := (s + ↑(g + v + U + J)) * P + ↑(g * J) * (s + l)
    let Q := s * T + ↑(J * v) * P
    Q ≠ 0 ∧ 1 / 2 < ((Q + ↑(g * J) * ↑(C * F) + O * T + O * r * (s * T)) / Q).re := by
  have hl : 0 ≤ (C + D + F) ^ 2 - 2 * (C * F) := by
    rw [show (C + D + F) ^ 2 - 2 * (C * F) = C ^ 2 + D ^ 2 + F ^ 2 + 2 * D * (C + F) by ring]
    positivity
  have hw : 0 ≤ (g + v + U + J) ^ 2 - 2 * (g * J + J * v) := by
    rw [show (g + v + U + J) ^ 2 - 2 * (g * J + J * v) =
      (g + v + U) ^ 2 + J ^ 2 + 2 * U * J by ring]
    positivity
  obtain ⟨hq, ht, hs⟩ := certificates (C + D + F) (C * F) (g + v + U + J) (g * J) (J * v) ω
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) hl hw
  exact combine _ _ _ _ _ O r ho hr hq ht hs


set_option maxHeartbeats 800000 in
-- Elimination expands the products of the grouped rates.
/-- Eliminate the four derivative rows with w the combined p+c amplitude.
The identity holds at any complex s, including roots of the denominator. -/
theorem eliminate (s C D F g v U J O r x t w c u : ℂ)
    (ht : (s + (C + D + F)) * t = -C * (x + w)) (hw : s * w = F * t - J * c)
    (hc : (s + (g + v + U + J)) * c = g * w - v * u) (hu : s * u = J * c - O * (1 + s * r) * x) :
    let l := C + D + F
    let P := s * (s + l) + C * F
    let T := (s + (g + v + U + J)) * P + g * J * (s + l)
    let Q := s * T + J * v * P
    Q * (x - u) = (Q + g * J * (C * F) + O * T + O * r * (s * T)) * x := by
  intro l P T Q
  have he : P * w = -(C * F) * x - J * (s + l) * c := by
    unfold P l
    linear_combination F * ht + (s + (C + D + F)) * hw
  have he' : T * c = -g * (C * F) * x - v * P * u := by
    unfold T
    linear_combination P * hc + g * he
  unfold Q
  linear_combination -T * hu - J * he'

/-- Dissipation estimate for every solution of the limiting frequency rows. -/
theorem dissipation (C D F g v U J O r ω : ℝ)
    (hc : 0 < C) (hd : 0 < D) (hf : 0 < F) (hg : 0 < g)
    (hv : 0 < v) (hu : 0 < U) (hj : 0 < J) (ho : 0 ≤ O) (hr : 0 ≤ r)
    (x t w c u : ℂ) :
    let s := (ω : ℂ) * Complex.I
    (s + (C + D + F)) * t = -C * (x + w) → s * w = F * t - J * c →
    (s + (g + v + U + J)) * c = g * w - v * u → s * u = J * c - O * (1 + s * r) * x →
    Complex.normSq x / 2 ≤ pair (x - u) x := by
  intro s ht hw hcc huu
  have he := eliminate s C D F g v U J O r x t w c u ht hw hcc huu
  have h := frequency C D F g v U J O r ω hc hd hf hg hv hu hj ho hr
  dsimp only at h he
  push_cast at h
  obtain ⟨hne, hbound⟩ := h
  have aux (Q N : ℂ) (hn : Q ≠ 0) (hb : 1 / 2 < (N / Q).re)
      (e : Q * (x - u) = N * x) : Complex.normSq x / 2 ≤ pair (x - u) x := by
    have eq : x - u = N / Q * x := by
      rw [div_mul_eq_mul_div, eq_div_iff hn, mul_comm, e]
    rw [eq, show pair (N / Q * x) x = (N / Q).re * Complex.normSq x by
      simp only [pair, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
      ring]
    linarith only [mul_le_mul_of_nonneg_right hb.le (Complex.normSq_nonneg x)]
  exact aux _ _ hne hbound he

end LeanTheory.CRN.Design.Phase
