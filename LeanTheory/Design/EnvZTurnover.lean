/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZPoolCluster

/-! # Comparing the two branches without a bound on dilution -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

/-- Maximum turnover of the transfer branch, allowing instantaneous
binding of available OmpR and no time lost on the ADP branch. -/
def ceiling (C D F J : ℝ) := C * F * J / ((C + D + F) * J + C * F)

/-- Competition for free sensor constrains the two potential coefficients
jointly. Their individual upper bounds cannot be attained together. -/
theorem branch_budget {q : Chain} {O : ℝ} (l : Potential q O) (ho : 0 ≤ O) :
    let ν := ceiling q.C q.D q.F q.J
    0 < ν ∧ l.rate ≤ ν ∧ ν * l.a ≤ competition q * (ν - l.rate) := by
  intro ν
  let P := q.C * q.F * q.J
  let Q := (q.C + q.D + q.F) * q.J + q.C * q.F
  let S := q.B * (q.D + q.F) * q.J
  have hB := q.hB
  have hC := q.hC
  have hD := q.hD
  have hF := q.hF
  have hJ := q.hJ
  have hP : 0 < P := by unfold P; positivity
  have hQ : 0 < Q := by unfold Q; positivity
  have hS : 0 < S := by unfold S; positivity
  have hν : 0 < ν := div_pos hP hQ
  have ha := (l.bounds ho).1
  have hpc := (l.bounds ho).2.2.2.1
  have hp : l.rate ≤ q.J * (l.p + 1) := by
    linarith only [l.exit,mul_nonneg q.hI.le (sub_nonneg.mpr hpc),
      mul_le_mul_of_nonneg_left hpc hJ.le]
  have h : S * l.a + Q * l.rate ≤ P := by
    unfold S P Q
    linarith only [mul_le_mul_of_nonneg_left hp (mul_pos hC hF).le,
      congrArg (fun z => (q.D + q.F) * q.J * z) l.free,
      congrArg (fun z => q.C * q.J * z) l.atp]
  have e : ν * Q = P := div_mul_cancel₀ _ hQ.ne'
  have e' : competition q * S = P := by
    unfold competition S P
    field_simp
  refine ⟨hν, (le_div_iff₀ hQ).mpr (by linarith only [h,mul_nonneg hS.le ha]),?_⟩
  apply le_of_mul_le_mul_left _ hS
  linarith only [mul_le_mul_of_nonneg_left h hν.le,
    congrArg (fun z => z * l.rate) e,
    congrArg (fun z => z * (ν - l.rate)) e']


/-- A sufficient width test comparing only kinetic rates. The second
alternative is independent of the ADP capture rate. -/
def turnoverTest (k : Fin 11 → ℝ) (R : ℝ) : Prop :=
  let ν := ceiling (k 2) (k 3) (k 4) (k 7)
  let K := k 9 + k 10
  (ratio k ≤ 6 / 5 ∧ ν ≤ k 9 + 6 / 5 * K) ∨
    (ν + k 8 * (3 / 10 * R) * ((k 10 + ν) / K)) / k 0 +
      max 0 ((k 10 + ν) / K - 1) ≤ 6 / 5

/-- The two alternatives control the range of the potential in
different ways, either by competition or by release. -/
theorem turnover_width {q : Chain} {O H : ℝ} (l : Potential q O)
    (ho : 0 ≤ O) (ho' : O ≤ q.K) (hH : q.H ≤ H)
    (h : let ν := ceiling q.C q.D q.F q.J
         (competition q ≤ 6 / 5 ∧ ν ≤ q.K - O + 6 / 5 * q.K) ∨
           (ν + H * ((O + ν) / q.K)) / q.A + max 0 ((O + ν) / q.K - 1) ≤ 6 / 5) :
    l.a + l.extra ≤ 6 / 5 := by
  let ν := ceiling q.C q.D q.F q.J
  obtain ⟨hν,hr,ha⟩ := branch_budget l ho
  have hK := q.hK
  rcases h with ⟨h₁,h₂⟩|h
  · have hx : ν * l.extra ≤ 6 / 5 * l.rate := by
      unfold Potential.extra
      rw [mul_max_of_nonneg _ _ hν.le,mul_zero]
      refine max_le (mul_nonneg (by norm_num) l.nonneg) ?_
      rw [mul_sub,mul_one,← mul_div_assoc,sub_le_iff_le_add,div_le_iff₀ hK]
      linarith only [mul_le_mul_of_nonneg_right h₂ l.nonneg,
        mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr ho')]
    apply le_of_mul_le_mul_left _ hν
    unfold ν at hx
    linarith only [ha,hx,mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hr)]
  · apply le_trans _ h
    have hd := div_le_div_of_nonneg_right (add_le_add le_rfl hr : O + _ ≤ O + _) hK.le
    refine add_le_add ((le_div_iff₀ q.hA).mpr ?_) (max_le_max le_rfl (sub_le_sub hd le_rfl))
    rw [mul_comm,l.adp]
    exact add_le_add hr (mul_le_mul hH hd (div_nonneg (add_nonneg ho l.nonneg) hK.le)
      (q.hH.le.trans hH))


/-- Existence with the required width, including the case in which
the competition ratio itself exceeds the bound. -/
theorem turnover_potential (k : Fin 11 → ℝ) (m E R f : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 30 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (h : turnoverTest k R) :
    ∃ l : Potential (freeze k x hk hx.1) (k 10), l.a + l.extra ≤ 6 / 5 := by
  let q := freeze k x hk hx.1
  let ν := ceiling (k 2) (k 3) (k 4) (k 7)
  let H := k 8 * (3 / 10 * R)
  have hr : 0 < R := by linarith
  have hK : 0 < q.K := q.hK
  have hH : q.H ≤ H := by
    apply mul_le_mul_of_nonneg_left _ (hk 8).le
    linarith [hx.1 7,mul_le_mul_of_nonneg_right hf₁ hr.le]
  have hn : Nonempty (Potential q (k 10)) := by
    by_cases hα : ratio k ≤ 6 / 5
    · apply equilibrium_potential k m E R x hk hm hx tx
      change ratio k * E ≤ x 6
      have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun tx 0
      linarith [mul_le_mul_of_nonneg_right hα hE.le,mul_le_mul_of_nonneg_right hf₀ hr.le,
        hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 5]
    have h' := Or.resolve_left h (fun hh => hα hh.1)
    apply potential_exists
    have hv : 0 < ν := div_pos (mul_pos (mul_pos (hk 2) (hk 4)) (hk 7))
      (add_pos (mul_pos (add_pos (add_pos (hk 2) (hk 3)) (hk 4)) (hk 7)) (mul_pos (hk 2) (hk 4)))
    have hl : (ν + H * ((k 10 + ν) / q.K)) / q.A ≤ 6 / 5 :=
      (le_add_of_nonneg_right (le_max_left _ _)).trans h'
    have ha : 6 / 5 ≤ competition q := le_of_not_ge hα
    have hc := (div_le_iff₀ q.hA).mp (hl.trans ha)
    have hu := mul_le_mul hH (div_le_div_of_nonneg_right (le_add_of_nonneg_right hv.le) hK.le)
      (div_nonneg (hk 10).le hK.le) (q.hH.le.trans hH)
    linarith only [hc,hu,hv]
  obtain ⟨l⟩ := hn
  refine ⟨l,turnover_width l (hk 10).le (le_add_of_nonneg_left (hk 9).le) hH ?_⟩
  rcases h with ⟨h₁,h₂⟩|h'
  · left
    refine ⟨h₁,?_⟩
    change ν ≤ k 9 + k 10 - k 10 + 6 / 5 * (k 9 + k 10)
    rw [add_sub_cancel_right]
    exact h₂
  · exact Or.inr h'

end LeanTheory.CRN.Design.Sensor
