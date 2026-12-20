/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZNoteContraction

/-!
# EnvZ–OmpR under growth dilution: global convergence by the diameter argument

Main result (`diameter_global`, paper Prop. 9.6): if all rates are positive,
`m > m₀ = max{k₂, k₃, k₁₁, k₁₁ + k₃ − k₂}` (paper indexing; Lean `k 1, k 2, k 10`) and `x⋆` is a
positive equilibrium, every nonnegative growth trajectory converges to `x⋆`.

Proof. With `δ = x − x⋆` define seven potentials (`pot`, Lean indices `0,…,6` = paper `w₁,…,w₇`)
`u₁ = δt`, `u₂ = 0`, `u₃ = −δp`, `u₄ = u₃ − δc`, `u₅ = u₄ − δy`, `u₆ = u₅ − δh`, `u₇ = u₅ + δa`.
Along the field (`pot_growthField`) `u̇ᵢ = Hᵢ − H₂ − m uᵢ + Rᵢ`, where `H` (`driftH`, `driftX`) is
linear in `u` with coefficients depending on `p`, `a`, `r⋆`, `y⋆`, and `R` (`poolR`) consists of
pool terms. If `uᵢ` is maximal and `uⱼ` minimal, `Hᵢ − Hⱼ ≤ M (uᵢ − uⱼ)` (`driftH_sub_le`).
Hence the diameter `D = maxᵢⱼ (uᵢ − uⱼ)` (`diam`) has upper right Dini derivative
`≤ −(m − M) D + g(t)` with `g → 0` (`eventually_slope_sup'_lt`), so `D → 0`
(`tendsto_zero_of_slope_le`); every `|δᵢ|` is at most `2D + |E_x − E| + |I_x − I|`
(`abs_sub_le_diam`).
-/

@[expose] public section
noncomputable section

namespace LeanTheory.CRN.Design.Growth

open Filter Topology Set

/-! ### Potential coordinates -/

/-- Weights of the potentials `u₁,…,u₇` (Lean `0,…,6`) as linear functions of the deviation
`δ = (δa, δz, δt, δp, δr, δc, δy, δh)`. -/
def potW : Fin 7 → Fin 8 → ℝ :=
  ![![0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, -1, 0, 0],
    ![0, 0, 0, -1, 0, -1, -1, 0],
    ![0, 0, 0, -1, 0, -1, -1, -1],
    ![1, 0, 0, -1, 0, -1, -1, 0]]

/-- The potentials of a vector `d` (a deviation or a field value). -/
def pot (d : Fin 8 → ℝ) (i : Fin 7) : ℝ := ∑ l, potW i l * d l

theorem pot_eq (d : Fin 8 → ℝ) :
    pot d = ![d 2, 0, -d 3, -d 3 - d 5, -d 3 - d 5 - d 6, -d 3 - d 5 - d 6 - d 7,
      d 0 - d 3 - d 5 - d 6] := by
  funext i
  fin_cases i <;> simp [pot, potW, Fin.sum_univ_eight] <;> ring

/-- The drift `H` of the potentials, with coefficients `bp = k₆p`, `br = k₆r⋆`, `ka = k₉a`,
`ky = k₉y⋆` (paper indexing). -/
def driftH (k : Fin 11 → ℝ) (bp br ka ky : ℝ) (u : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![k 2 * (u 3 - u 0) + k 3 * (u 1 - u 0) - k 2 * (u 6 - u 5),
    k 4 * (u 0 - u 1),
    br * (u 1 - u 2) + bp * (u 5 - u 2) + k 6 * (u 3 - u 2),
    k 7 * (u 2 - u 3),
    ka * (u 3 - u 4) + k 9 * (u 5 - u 4) + ky * (u 6 - u 4),
    k 10 * (u 4 - u 5),
    k 1 * (u 3 - u 0) + (k 10 + k 0) * (u 4 - u 6) + (k 10 - k 1) * (u 6 - u 5)]

/-- The drift along the trajectory state `x`, relative to the equilibrium `xs`. -/
def driftX (k : Fin 11 → ℝ) (x xs : Fin 8 → ℝ) : Fin 7 → ℝ :=
  driftH k (k 5 * x 3) (k 5 * xs 4) (k 8 * x 0) (k 8 * xs 6) (pot (x - xs))

/-- The pool terms. -/
def poolR (k : Fin 11 → ℝ) (x xs : Fin 8 → ℝ) : Fin 7 → ℝ :=
  ![k 2 * poolE x xs, 0, k 5 * x 3 * poolI x xs, 0, 0, 0, k 1 * poolE x xs]

/-- **Potential identity.** Along the growth field, `u̇ᵢ = Hᵢ − H₂ − m uᵢ + Rᵢ`. -/
theorem pot_growthField {k : Fin 11 → ℝ} {m E I : ℝ} {xs : Fin 8 → ℝ} (hxs : Steady k m E I xs)
    (x : Fin 8 → ℝ) (i : Fin 7) :
    pot (growthField k m E I x) i =
      driftX k x xs i - driftX k x xs 1 - m * pot (x - xs) i + poolR k x xs i := by
  have e := steady_eqs hxs
  rw [growthField_eq] at e
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4
  have e5 := e 5; have e6 := e 6; have e7 := e 7
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, neg_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [driftX, poolR, pot_eq, growthField_eq, driftH, poolE, poolI, Pi.sub_apply]
  fin_cases i <;> simp
  · linear_combination e2
  · linear_combination -e3
  · linear_combination -e3 - e5
  · linear_combination -e3 - e5 - e6
  · linear_combination -e3 - e5 - e6 - e7
  · linear_combination e0 - e3 - e5 - e6

/-! ### The pointwise diameter inequality -/

/-- The rate bound `M = max{k₂, k₃, k₁₁, k₁₁ + k₃ − k₂}` (paper indexing). -/
def rateM (k : Fin 11 → ℝ) : ℝ := max (max (k 1) (k 2)) (max (k 10) (k 10 + k 2 - k 1))

/-- The admissible growth at a top (or bottom) row. -/
def topT (k : Fin 11 → ℝ) : Fin 7 → ℝ := ![k 2, 0, 0, 0, 0, 0, max (k 1) (k 10)]

theorem segment_le {d s D : ℝ} (hs : 0 ≤ s) (hsD : s ≤ D) : d * s ≤ max d 0 * D := by
  rcases le_total d 0 with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

theorem topT_le (k : Fin 11 → ℝ) (i : Fin 7) (hk : ∀ i, 0 ≤ k i) : topT k i ≤ rateM k := by
  have := hk 1; have := hk 2; have := hk 10
  unfold rateM topT
  fin_cases i <;> simp <;> grind

theorem topT_add_le (k : Fin 11 → ℝ) (hk : ∀ i, 0 ≤ k i) {i j : Fin 7} (hij : i ≠ j)
    (h06 : ¬(i = 0 ∧ j = 6)) (h60 : ¬(i = 6 ∧ j = 0)) : topT k i + topT k j ≤ rateM k := by
  have := hk 1; have := hk 2; have := hk 10
  unfold rateM topT
  fin_cases i <;> fin_cases j <;> simp at hij h06 h60 ⊢ <;> grind

theorem sum_pos_parts_le (k : Fin 11 → ℝ) (hk : ∀ i, 0 ≤ k i) :
    max (k 1 - k 2) 0 + max (k 10 - k 1 + k 2) 0 ≤ rateM k := by
  have := hk 2
  unfold rateM
  grind

theorem driftH_neg (k : Fin 11 → ℝ) (bp br ka ky : ℝ) (u : Fin 7 → ℝ) :
    driftH k bp br ka ky (-u) = -driftH k bp br ka ky u := by
  funext i
  fin_cases i <;> simp [driftH] <;> ring

section Pointwise

variable {k : Fin 11 → ℝ} (hk : ∀ i, 0 ≤ k i) {bp br ka ky : ℝ} (hbp : 0 ≤ bp) (hbr : 0 ≤ br)
  (hka : 0 ≤ ka) (hky : 0 ≤ ky)
include hk hbp hbr hka hky

/-- A row at the top of the potentials grows at most at rate `topT`. -/
theorem driftH_top {u : Fin 7 → ℝ} {i j : Fin 7} (hi : ∀ l, u l ≤ u i) (hj : ∀ l, u j ≤ u l) :
    driftH k bp br ka ky u i ≤ topT k i * (u i - u j) := by
  have hA := hk 0; have hB := hk 1; have hC := hk 2; have hD := hk 3; have hF := hk 4
  have hU := hk 6; have hJ := hk 7; have hN := hk 9; have hO := hk 10
  have h0 := hi 0; have h1 := hi 1; have h2 := hi 2; have h3 := hi 3; have h4 := hi 4
  have h5 := hi 5; have h6 := hi 6
  have g0 := hj 0; have g1 := hj 1; have g2 := hj 2; have g3 := hj 3; have g4 := hj 4
  have g5 := hj 5; have g6 := hj 6
  fin_cases i <;> simp only [driftH, topT, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul] at *
  · linarith [mul_nonneg hC (sub_nonneg.2 h3), mul_nonneg hD (sub_nonneg.2 h1),
      mul_nonneg hC (add_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 g6))]
  · linarith [mul_nonneg hF (sub_nonneg.2 h0)]
  · linarith [mul_nonneg hbr (sub_nonneg.2 h1), mul_nonneg hbp (sub_nonneg.2 h5),
      mul_nonneg hU (sub_nonneg.2 h3)]
  · linarith [mul_nonneg hJ (sub_nonneg.2 h2)]
  · linarith [mul_nonneg hka (sub_nonneg.2 h3), mul_nonneg hN (sub_nonneg.2 h5),
      mul_nonneg hky (sub_nonneg.2 h6)]
  · linarith [mul_nonneg hO (sub_nonneg.2 h4)]
  · have s1 := segment_le (d := k 10 - k 1) (sub_nonneg.2 h5)
      (show u 6 - u 5 ≤ u 6 - u j by linarith)
    have e : max (k 10 - k 1) 0 + k 1 = max (k 1) (k 10) := by grind
    have e2 : max (k 1) (k 10) * (u 6 - u j) = max (k 10 - k 1) 0 * (u 6 - u j) +
        k 1 * (u 6 - u j) := by rw [← e]; ring
    linarith [mul_nonneg hB (add_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 g0)),
      mul_nonneg (add_nonneg hO hA) (sub_nonneg.2 h4)]

omit hbp hbr hka hky in
/-- The exceptional pair: row 7 at the top, row 1 at the bottom (paper indexing). -/
theorem driftH_pair {u : Fin 7 → ℝ} (hi : ∀ l, u l ≤ u 6) (hj : ∀ l, u 0 ≤ u l) :
    driftH k bp br ka ky u 6 - driftH k bp br ka ky u 0 ≤ rateM k * (u 6 - u 0) := by
  have hA := hk 0; have hD := hk 3; have hO := hk 10
  have s1 := segment_le (d := k 1 - k 2) (sub_nonneg.2 (hj 3))
    (show u 3 - u 0 ≤ u 6 - u 0 by linarith [hi 3])
  have s2 := segment_le (d := k 10 - k 1 + k 2) (sub_nonneg.2 (hi 5))
    (show u 6 - u 5 ≤ u 6 - u 0 by linarith [hj 5])
  have hs := mul_le_mul_of_nonneg_right (sum_pos_parts_le k hk) (sub_nonneg.2 (hj 6))
  simp only [driftH, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero]
  linarith [mul_nonneg (add_nonneg hO hA) (sub_nonneg.2 (hi 4)),
    mul_nonneg hD (sub_nonneg.2 (hj 1))]

omit hbp hbr hka hky in
/-- The exceptional pair with the release term kept: row 7 at the top, row 1 at the bottom,
`H₇ − H₁ ≤ M (u₇ − u₁) − (k₁₁ + k₁)(u₇ − u₅)` (paper indexing). -/
theorem driftH_pair_sharp {u : Fin 7 → ℝ} (hi : ∀ l, u l ≤ u 6) (hj : ∀ l, u 0 ≤ u l) :
    driftH k bp br ka ky u 6 - driftH k bp br ka ky u 0 ≤
      rateM k * (u 6 - u 0) - (k 10 + k 0) * (u 6 - u 4) := by
  have hD := hk 3
  have s1 := segment_le (d := k 1 - k 2) (sub_nonneg.2 (hj 3))
    (show u 3 - u 0 ≤ u 6 - u 0 by linarith [hi 3])
  have s2 := segment_le (d := k 10 - k 1 + k 2) (sub_nonneg.2 (hi 5))
    (show u 6 - u 5 ≤ u 6 - u 0 by linarith [hj 5])
  have hs := mul_le_mul_of_nonneg_right (sum_pos_parts_le k hk) (sub_nonneg.2 (hj 6))
  simp only [driftH, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero]
  linarith [mul_nonneg hD (sub_nonneg.2 (hj 1))]

/-- **Pointwise diameter inequality.** If `uᵢ` is maximal and `uⱼ` minimal, then
`Hᵢ − Hⱼ ≤ M (uᵢ − uⱼ)`. -/
theorem driftH_sub_le {u : Fin 7 → ℝ} {i j : Fin 7} (hi : ∀ l, u l ≤ u i)
    (hj : ∀ l, u j ≤ u l) :
    driftH k bp br ka ky u i - driftH k bp br ka ky u j ≤ rateM k * (u i - u j) := by
  by_cases hij : i = j
  · subst hij; simp
  by_cases h60 : i = 6 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := h60
    exact driftH_pair hk hi hj
  by_cases h06 : i = 0 ∧ j = 6
  · obtain ⟨rfl, rfl⟩ := h06
    have := driftH_pair (bp := bp) (br := br) (ka := ka) (ky := ky) (u := -u) hk
      (fun l => by simpa using hj l) (fun l => by simpa using hi l)
    rw [driftH_neg] at this
    simp only [Pi.neg_apply] at this
    linarith
  have ht := driftH_top hk hbp hbr hka hky hi hj
  have hb := driftH_top (u := -u) hk hbp hbr hka hky (fun l => by simpa using hj l)
    (fun l => by simpa using hi l)
  rw [driftH_neg] at hb
  simp only [Pi.neg_apply] at hb
  have hs := mul_le_mul_of_nonneg_right (topT_add_le k hk hij h06 h60)
    (sub_nonneg.2 (hj i))
  linarith

end Pointwise

/-! ### Dini comparison for a finite maximum -/

/-- The right slopes of a finite maximum are eventually below `r` once the derivatives of all
**active** functions (those attaining the maximum at `t`) are below `r`. -/
theorem eventually_slope_sup'_lt {ι : Type*} [Fintype ι] [Nonempty ι] {φ : ι → ℝ → ℝ}
    {φ' : ι → ℝ} {t r : ℝ} (hd : ∀ n, HasDerivWithinAt (φ n) (φ' n) (Ici t) t)
    (hr : ∀ n, φ n t = Finset.univ.sup' Finset.univ_nonempty (fun n => φ n t) → φ' n < r) :
    ∀ᶠ z in 𝓝[>] t,
      slope (fun s => Finset.univ.sup' Finset.univ_nonempty (fun n => φ n s)) t z < r := by
  set f := fun s => Finset.univ.sup' Finset.univ_nonempty (fun n => φ n s) with hf
  obtain ⟨n0, -, hn0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun n => φ n t)
  have hc : ∀ n, ContinuousWithinAt (φ n) (Ioi t) t :=
    fun n => (hd n).continuousWithinAt.mono Ioi_subset_Ici_self
  have h1 : ∀ n, ∀ᶠ z in 𝓝[>] t, φ n t < f t → φ n z < φ n0 z := by
    intro n
    by_cases hn : φ n t < f t
    · have hε : 0 < (f t - φ n t) / 2 := by linarith
      have a := (hc n).eventually (gt_mem_nhds (show φ n t < φ n t + (f t - φ n t) / 2 by
        linarith))
      have b := (hc n0).eventually (lt_mem_nhds (show φ n0 t - (f t - φ n t) / 2 < φ n0 t by
        linarith))
      filter_upwards [a, b] with z ha hb _
      have : f t = φ n0 t := hn0
      linarith
    · exact Eventually.of_forall fun z h => absurd h hn
  have h2 : ∀ n, ∀ᶠ z in 𝓝[>] t, φ n t = f t → slope (φ n) t z < r := by
    intro n
    by_cases hn : φ n t = f t
    · filter_upwards [(hd n).Ioi_of_Ici.limsup_slope_le' (lt_irrefl t) (hr n hn)] with z hz _
        using hz
    · exact Eventually.of_forall fun z h => absurd h hn
  filter_upwards [eventually_all.2 h1, eventually_all.2 h2] with z h1z h2z
  obtain ⟨n, -, hn⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun n => φ n z)
  have hact : φ n t = f t := by
    by_contra hne
    have hlt : φ n t < f t :=
      lt_of_le_of_ne (Finset.le_sup' (fun n => φ n t) (Finset.mem_univ n)) hne
    have h3 := h1z n hlt
    have h4 := Finset.le_sup' (fun n => φ n z) (Finset.mem_univ n0)
    have h5 : f z = φ n z := hn
    linarith
  have hfz : f z = φ n z := hn
  have : slope f t z = slope (φ n) t z := by
    rw [slope_def_field, slope_def_field, hfz, hact]
  rw [this]
  exact h2z n hact

/-- **Comparison lemma, Dini form.** A nonnegative continuous function whose right slopes satisfy
`limsup (f(z) − f(t))/(z − t) ≤ −c f(t) + g(t)`, `c > 0`, `g → 0`, tends to `0`. -/
theorem tendsto_zero_of_slope_le {f g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hcont : ContinuousOn f (Ici 0))
    (hf : ∀ t, 0 ≤ t → ∀ r, -c * f t + g t < r → ∀ᶠ z in 𝓝[>] t, slope f t z < r)
    (hnn : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < c * ε / 2 := by positivity
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hg.eventually (Iio_mem_nhds hε2))
  set T0 := max T 0 with hT0
  have hT00 : 0 ≤ T0 := le_max_right _ _
  have hdec : Tendsto (fun t => f T0 * Real.exp (-c * (t - T0))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -c * (t - T0)) atTop atBot :=
      (tendsto_atTop_add_const_right _ (-T0) tendsto_id).const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (f T0)
  obtain ⟨T1, hT1⟩ := eventually_atTop.1 (hdec.eventually (Iio_mem_nhds (half_pos hε)))
  refine ⟨max T1 T0, fun t ht => ?_⟩
  have htT0 : T0 ≤ t := le_trans (le_max_right _ _) ht
  have key := le_gronwallBound_of_liminf_deriv_right_le (f := f)
    (f' := fun s => -c * f s + g s) (δ := f T0)
    (K := -c) (ε := c * ε / 2) (a := T0) (b := t)
    (hcont.mono fun s hs => le_trans hT00 hs.1)
    (fun s hs r hr => by
      have := (hf s (le_trans hT00 hs.1) r hr).frequently
      simpa [slope, smul_eq_mul, vsub_eq_sub] using this)
    le_rfl
    (fun s hs => by
      have h2 : g s < c * ε / 2 := hT s (le_trans (le_max_left _ _) hs.1)
      linarith)
    t ⟨htT0, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 (by linarith : -c ≠ 0)] at key
  beta_reduce at key
  have hexp := Real.exp_pos (-c * (t - T0))
  have hd : f T0 * Real.exp (-c * (t - T0)) < ε / 2 := hT1 t (le_trans (le_max_left _ _) ht)
  have h3 : c * ε / 2 / -c * (Real.exp (-c * (t - T0)) - 1) =
      ε / 2 * (1 - Real.exp (-c * (t - T0))) := by
    field_simp
    ring
  rw [h3] at key
  have h0 := hnn t (le_trans hT00 htT0)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  nlinarith

/-! ### The diameter along a trajectory -/

/-- The diameter `max_{i,j} (uᵢ − uⱼ)` of the potentials of `x − x⋆`. -/
def diam (x xs : Fin 8 → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun p : Fin 7 × Fin 7 => pot (x - xs) p.1 - pot (x - xs) p.2)

theorem sub_le_diam (x xs : Fin 8 → ℝ) (a b : Fin 7) :
    pot (x - xs) a - pot (x - xs) b ≤ diam x xs :=
  Finset.le_sup' (fun p : Fin 7 × Fin 7 => pot (x - xs) p.1 - pot (x - xs) p.2)
    (Finset.mem_univ (a, b))

theorem diam_nonneg (x xs : Fin 8 → ℝ) : 0 ≤ diam x xs := by
  simpa using sub_le_diam x xs 0 0

/-- Each coordinate deviation is controlled by the diameter and the pools. -/
theorem abs_sub_le_diam (x xs : Fin 8 → ℝ) (l : Fin 8) :
    |x l - xs l| ≤ 2 * diam x xs + |poolE x xs| + |poolI x xs| := by
  have d := sub_le_diam x xs
  have d64 := d 6 4; have d46 := d 4 6; have d30 := d 3 0; have d03 := d 0 3
  have d65 := d 6 5; have d56 := d 5 6; have d01 := d 0 1; have d10 := d 1 0
  have d12 := d 1 2; have d21 := d 2 1; have d52 := d 5 2; have d25 := d 2 5
  have d23 := d 2 3; have d32 := d 3 2; have d34 := d 3 4; have d43 := d 4 3
  have d45 := d 4 5; have d54 := d 5 4
  clear d
  simp only [pot_eq, Fin.isValue, Pi.sub_apply, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one] at *
  have := le_abs_self (poolE x xs); have := neg_abs_le (poolE x xs)
  have := le_abs_self (poolI x xs); have := neg_abs_le (poolI x xs)
  have := diam_nonneg x xs
  unfold poolE poolI at *
  fin_cases l <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    refine abs_le.2 ⟨?_, ?_⟩ <;> linarith

theorem continuous_pot (i : Fin 7) : Continuous fun d : Fin 8 → ℝ => pot d i := by
  unfold pot
  fun_prop

namespace GrowthTrajectory

variable {k : Fin 11 → ℝ} {m E I : ℝ} {x : ℝ → Fin 8 → ℝ}

theorem hasDerivWithinAt_pot (hx : GrowthTrajectory k m E I x) (xs : Fin 8 → ℝ) (i : Fin 7)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => pot (x s - xs) i) (pot (growthField k m E I (x t)) i)
      (Ici t) t := by
  unfold pot
  simp only [Pi.sub_apply]
  exact HasDerivWithinAt.fun_sum fun l _ => ((hx.comp l ht).sub_const (xs l)).const_mul (potW i l)

theorem continuousOn_pot (hx : GrowthTrajectory k m E I x) (xs : Fin 8 → ℝ) (i : Fin 7) :
    ContinuousOn (fun s => pot (x s - xs) i) (Ici 0) :=
  (continuous_pot i).comp_continuousOn (hx.continuousOn.sub continuousOn_const)

theorem continuousOn_diam (hx : GrowthTrajectory k m E I x) (xs : Fin 8 → ℝ) :
    ContinuousOn (fun s => diam (x s) xs) (Ici 0) :=
  ContinuousOn.finset_sup'_apply Finset.univ_nonempty
    fun p _ => (hx.continuousOn_pot xs p.1).sub (hx.continuousOn_pot xs p.2)

end GrowthTrajectory

/-- The pool terms are small: `|Rₗ| ≤ (k₃ + k₂)|E_x − E| + k₆ (S + |E_x − E|) |I_x − I|`, where
`S` is the sensor pool of `x⋆` (paper indexing). -/
theorem abs_poolR_le {k : Fin 11 → ℝ} (hk : ∀ i, 0 ≤ k i) {x xs : Fin 8 → ℝ}
    (hx : ∀ i, 0 ≤ x i) (l : Fin 7) :
    |poolR k x xs l| ≤ (k 2 + k 1) * |poolE x xs| +
      k 5 * ((xs 0 + xs 1 + xs 2 + xs 3 + xs 5 + xs 7) + |poolE x xs|) * |poolI x xs| := by
  have hB := hk 1; have hC := hk 2; have hb := hk 5
  have h3 : x 3 ≤ (xs 0 + xs 1 + xs 2 + xs 3 + xs 5 + xs 7) + |poolE x xs| := by
    have := le_abs_self (poolE x xs)
    have := hx 0; have := hx 1; have := hx 2; have := hx 5; have := hx 7
    unfold poolE at *
    linarith
  have hE := abs_nonneg (poolE x xs); have hI := abs_nonneg (poolI x xs)
  have hp := hx 3
  have m1 : k 5 * x 3 * |poolI x xs| ≤
      k 5 * ((xs 0 + xs 1 + xs 2 + xs 3 + xs 5 + xs 7) + |poolE x xs|) * |poolI x xs| :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hb) hI
  have m2 : 0 ≤ k 5 * x 3 * |poolI x xs| := by positivity
  fin_cases l <;> simp only [poolR, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, abs_zero, abs_mul,
    abs_of_nonneg hB, abs_of_nonneg hC, abs_of_nonneg hb, abs_of_nonneg hp] <;> nlinarith

/-- **Global convergence above the diameter threshold (paper Prop. 9.6).** Let all rates
be positive and `m > m₀ = max{k₂, k₃, k₁₁, k₁₁ + k₃ − k₂}` (paper indexing; Lean
`k 1, k 2, k 10, k 10 + k 2 − k 1`). If `x⋆` is a positive equilibrium of the growth system,
every trajectory that stays nonnegative converges to `x⋆`. -/
theorem diameter_global {k : Fin 11 → ℝ} {m E I : ℝ} (hk : ∀ i, 0 < k i)
    (hm : max (max (k 1) (k 2)) (max (k 10) (k 10 + k 2 - k 1)) < m)
    {xs : Fin 8 → ℝ} (hxs : PositiveSteady k m E I xs)
    {x : ℝ → Fin 8 → ℝ} (hx : GrowthTrajectory k m E I x)
    (hnn : ∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i) : Tendsto x atTop (𝓝 xs) := by
  have hk0 : ∀ i, 0 ≤ k i := fun i => (hk i).le
  have hxp : ∀ i, 0 ≤ xs i := fun i => (hxs.1 i).le
  have hM : rateM k < m := hm
  have hm0 : 0 < m := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hm
    |>.trans' (hk 1)
  have hpE := hx.tendsto_poolE hm0 hxs.2
  have hpI := hx.tendsto_poolI hm0 hxs.2
  set S := xs 0 + xs 1 + xs 2 + xs 3 + xs 5 + xs 7 with hS
  set ρ : ℝ → ℝ := fun t => (k 2 + k 1) * |poolE (x t) xs| +
    k 5 * (S + |poolE (x t) xs|) * |poolI (x t) xs| with hρ
  have hg : Tendsto (fun t => 2 * ρ t) atTop (𝓝 0) := by
    have := (((hpE.abs).const_mul (k 2 + k 1)).add
      (((hpE.abs.const_add S).const_mul (k 5)).mul hpI.abs)).const_mul 2
    simpa using this
  have hf : Tendsto (fun t => diam (x t) xs) atTop (𝓝 0) := by
    refine tendsto_zero_of_slope_le (c := m - rateM k) (by linarith) (hx.continuousOn_diam xs)
      ?_ (fun t _ => diam_nonneg _ _) hg
    intro t ht r hr
    refine eventually_slope_sup'_lt (ι := Fin 7 × Fin 7)
      (φ := fun p s => pot (x s - xs) p.1 - pot (x s - xs) p.2)
      (φ' := fun p => pot (growthField k m E I (x t)) p.1 - pot (growthField k m E I (x t)) p.2)
      (fun p => (hx.hasDerivWithinAt_pot xs p.1 ht).sub (hx.hasDerivWithinAt_pot xs p.2 ht))
      ?_
    rintro ⟨i, j⟩ hact
    change pot (x t - xs) i - pot (x t - xs) j = diam (x t) xs at hact
    change pot (growthField k m E I (x t)) i - pot (growthField k m E I (x t)) j < r
    have hi : ∀ l, pot (x t - xs) l ≤ pot (x t - xs) i := fun l => by
      linarith [sub_le_diam (x t) xs l j]
    have hj : ∀ l, pot (x t - xs) j ≤ pot (x t - xs) l := fun l => by
      linarith [sub_le_diam (x t) xs i l]
    have hx3 := hnn t ht 3; have hx0 := hnn t ht 0
    have hH := driftH_sub_le hk0 (mul_nonneg (hk0 5) hx3) (mul_nonneg (hk0 5) (hxp 4))
      (mul_nonneg (hk0 8) hx0) (mul_nonneg (hk0 8) (hxp 6)) hi hj
    rw [pot_growthField hxs.2, pot_growthField hxs.2]
    unfold driftX
    have hRi := abs_poolR_le hk0 (hnn t ht) (xs := xs) i
    have hRj := abs_poolR_le hk0 (hnn t ht) (xs := xs) j
    have hRi' := le_abs_self (poolR k (x t) xs i)
    have hRj' := neg_abs_le (poolR k (x t) xs j)
    have hD : rateM k * diam (x t) xs - m * diam (x t) xs = -(m - rateM k) * diam (x t) xs := by
      ring
    rw [hact] at hH
    have : 2 * ρ t = 2 * ((k 2 + k 1) * |poolE (x t) xs| +
        k 5 * (S + |poolE (x t) xs|) * |poolI (x t) xs|) := rfl
    nlinarith
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun t => 2 * diam (x t) xs + |poolE (x t) xs| + |poolI (x t) xs|) atTop
      (𝓝 0) := by
    simpa using ((hf.const_mul 2).add hpE.abs).add hpI.abs
  refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) hlim
  rw [Real.norm_eq_abs]
  exact abs_sub_le_diam (x t) xs i

end LeanTheory.CRN.Design.Growth
