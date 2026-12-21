/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZTail
public import LeanTheory.Design.EnvZOptimum

/-! # Convergence in the rare-capture regime -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Phase
open Filter Set
open scoped Topology

/-- A nonnegative equilibrium with ADP-bound EnvZ and free OmpR present
has every species present. -/
theorem interior_steady (k : Fin 11 → ℝ) (m E R : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hx : Growth.Steady k m E R x) (hn : ∀ i, 0 ≤ x i)
    (h₀ : 0 < x 0) (h₄ : 0 < x 4) : ∀ i, 0 < x i := by
  have h₁ : 0 < x 1 := by
    by_contra! h
    have e := hx 1
    simp [-mul_eq_zero, envz_field, le_antisymm h (hn 1)] at e
    linarith only [e,mul_pos (hk 0) h₀,mul_nonneg (hk 3).le (hn 2),
      mul_nonneg (hk 7).le (hn 5),mul_nonneg hm he.le]
  have h₂ : 0 < x 2 := by
    by_contra! h
    have e := hx 2
    apply (mul_pos (hk 2) h₁).ne'
    simpa [-mul_eq_zero, envz_field, le_antisymm h (hn 2)] using e
  have h₃ : 0 < x 3 := by
    by_contra! h
    have e := hx 3
    simp [-mul_eq_zero, envz_field, le_antisymm h (hn 3)] at e
    linarith only [e,mul_pos (hk 4) h₂,mul_nonneg (hk 6).le (hn 5)]
  have h₅ : 0 < x 5 := by
    by_contra! h
    have e := hx 5
    apply (mul_pos (mul_pos (hk 5) h₃) h₄).ne'
    simpa [-mul_eq_zero, envz_field, le_antisymm h (hn 5)] using e
  have h₆ : 0 < x 6 := by
    by_contra! h
    have e := hx 6
    simp [-mul_eq_zero, envz_field, le_antisymm h (hn 6)] at e
    linarith only [e,mul_pos (hk 7) h₅,mul_nonneg (hk 9).le (hn 7)]
  have h₇ : 0 < x 7 := by
    by_contra! h
    have e := hx 7
    apply (mul_pos (mul_pos (hk 8) h₀) h₆).ne'
    simpa [-mul_eq_zero, envz_field, le_antisymm h (hn 7)] using e
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  · exact h₆
  · exact h₇


/-- At zero dilution each transfer pool is proportional to free ADP-bound
EnvZ, and the output is fixed by absolute concentration robustness. -/
theorem closed_balances (k : Fin 11 → ℝ) (E R : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hx : Growth.PositiveSteady k 0 E R x) :
    x 6 = envzACRValue k ∧ k 1 * x 1 = k 0 * x 0 ∧
    (k 3 + k 4) * x 2 = k 2 * x 1 ∧ k 7 * x 5 = k 4 * x 2 ∧
    k 10 * x 7 = k 7 * x 5 ∧ (k 6 + k 7) * x 5 = k 5 * x 3 * x 4 := by
  have hs : envzNet.IsPosSteadyState k x := by
    refine ⟨hx.1, ?_⟩
    funext i
    simpa using hx.2 i
  refine ⟨envz_steady_OmpRP hk hs, ?_⟩
  have h := hs.2
  rw [envz_field] at h
  have e₀ := congrFun h 0
  have e₂ := congrFun h 2
  have e₃ := congrFun h 3
  have e₄ := congrFun h 4
  have e₅ := congrFun h 5
  have e₇ := congrFun h 7
  simp only [Matrix.cons_val_zero, Matrix.cons_val,
    Fin.isValue, Pi.zero_apply] at e₀ e₂ e₃ e₄ e₅ e₇
  constructor
  · linarith only [e₀,e₇]
  constructor
  · linarith only [e₂]
  constructor
  · linarith only [e₃,e₅]
  constructor
  · linarith only [e₄,e₅]
  · linarith only [e₅]

/-- Uniqueness of the positive undiluted equilibrium on prescribed totals. -/
theorem closed_unique (k : Fin 11 → ℝ) (E R : ℝ) (hk : ∀ i, 0 < k i)
    (x y : Fin 8 → ℝ) (hx : Growth.PositiveSteady k 0 E R x)
    (hy : Growth.PositiveSteady k 0 E R y)
    (tx : envzCons x = ![E, R]) (ty : envzCons y = ![E, R]) : x = y := by
  wlog h : x 0 ≤ y 0 generalizing x y
  · exact (this y x hy hx ty tx (le_of_not_ge h)).symm
  obtain ⟨a,b,c,d,e,f⟩ := closed_balances k E R x hk hx
  obtain ⟨a',b',c',d',e',f'⟩ := closed_balances k E R y hk hy
  have h₁ : x 1 ≤ y 1 := by
    apply le_of_mul_le_mul_left _ (hk 1)
    rw [b,b']
    exact mul_le_mul_of_nonneg_left h (hk 0).le
  have h₂ : x 2 ≤ y 2 := by
    apply le_of_mul_le_mul_left _ (add_pos (hk 3) (hk 4))
    rw [c,c']
    exact mul_le_mul_of_nonneg_left h₁ (hk 2).le
  have h₅ : x 5 ≤ y 5 := by
    apply le_of_mul_le_mul_left _ (hk 7)
    rw [d,d']
    exact mul_le_mul_of_nonneg_left h₂ (hk 4).le
  have h₇ : x 7 ≤ y 7 := by
    apply le_of_mul_le_mul_left _ (hk 10)
    rw [e,e']
    exact mul_le_mul_of_nonneg_left h₅ (hk 7).le
  have e₁ : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun tx 0
  have e₂ : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun ty 0
  have r₁ : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
  have r₂ : y 4 + y 5 + y 6 + y 7 = R := congrFun ty 1
  have h₃ : y 3 ≤ x 3 := by linarith
  have h₄ : y 4 ≤ x 4 := by linarith
  have he : x 3 ≤ y 3 := by
    apply le_of_mul_le_mul_right _ (hy.1 4)
    apply le_of_mul_le_mul_left _ (hk 5)
    rw [← mul_assoc, ← mul_assoc, ← f']
    exact (mul_le_mul_of_nonneg_left h₄ (mul_pos (hk 5) (hx.1 3)).le).trans
      (f.ge.trans (mul_le_mul_of_nonneg_left h₅ (add_pos (hk 6) (hk 7)).le))
  funext i
  fin_cases i <;> simp only [Fin.isValue, Fin.reduceFinMk] <;> linarith


/-- A forward solution remaining eventually near the rare-capture data
converges to the unique positive equilibrium in its prescribed class.
This includes zero dilution and requires no local stability assumption. -/
theorem rare_convergence (p : Rates) (r E₀ K₀ X₀ : ℝ)
    (hc : 0 < p 0) (hd : 0 < p 1) (hf : 0 < p 2) (hg : 0 < p 3)
    (hv : 0 < p 4) (hu : 0 < p 5) (hj : 0 < p 6) (ho : 0 ≤ p 7) (hr : 0 ≤ r)
    (hρ : p 8 = p 7 * r) (hb : p 9 = 0) (hm : p 10 = 0) (hK : 0 < K₀) (hX : 0 < X₀) :
    ∃ U ∈ 𝓝 (((p, r, 0, E₀, K₀, 0), X₀) : Regime × ℝ),
    ∀ (k : Fin 11 → ℝ) (m E R : ℝ) (y : ℝ → Fin 8 → ℝ),
      (∀ i, 0 < k i) → 0 ≤ m → 0 < E →
      (∀ t, 0 < t → envzCons (y t) = ![E, R]) → (∀ t, 0 < t → ∀ i, 0 ≤ y t i) →
      (∀ t, 0 < t → ∀ i, HasDerivAt (fun s => y s i) (velocity k m E R (y t) i) t) →
      (∀ᶠ t in atTop, (regime k m E (y t), poolX (y t)) ∈ U) →
      ∃ w, Growth.PositiveSteady k m E R w ∧ envzCons w = ![E, R] ∧
        Tendsto y atTop (𝓝 w) ∧
        ∀ x, Growth.PositiveSteady k m E R x → envzCons x = ![E, R] → x = w := by
  obtain ⟨V,hV,H⟩ := all_clusters_steady p r E₀ K₀ X₀ hc hd hf hg hv hu hj ho hr
    hρ hb hm hK hX
  let s₀ : Regime × ℝ := ((p,r,0,E₀,K₀,0),X₀)
  have hnear : ∀ᶠ s in 𝓝 s₀, p 3 / 2 < s.1.1 3 :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds (half_lt_self hg)
  refine ⟨_, Filter.inter_mem hV hnear, ?_⟩
  intro k m E R y hk hmg hE hy hn hdy htail
  have hstat := H k m E R y hk hmg hE hy hn hdy (htail.mono fun _ h => h.1)
  have hpos (x) (hx : MapClusterPt x atTop y) :
      Growth.PositiveSteady k m E R x ∧ envzCons x = ![E, R] := by
    obtain ⟨he,ht,hnn,h₀⟩ := hstat x hx
    have hcl : IsClosed {z : Fin 8 → ℝ | p 3 / 2 ≤ k 5 * z 4} :=
      isClosed_le continuous_const (continuous_const.mul (continuous_apply 4))
    have hg' : p 3 / 2 ≤ k 5 * x 4 :=
      hcl.mem_of_mapClusterPt hx (htail.mono fun t h => (show p 3 / 2 < k 5 * y t 4 from h.2).le)
    have h₄ := pos_of_mul_pos_right ((half_pos hg).trans_le hg') (hk 5).le
    exact ⟨⟨interior_steady k m E R x hk hmg hE he hnn h₀ h₄,he⟩,ht⟩
  have hcompact : IsCompact (Icc (0 : Fin 8 → ℝ) (fun _ => E + R)) := isCompact_Icc
  have hmem : ∀ᶠ t in atTop, y t ∈ Icc 0 (fun _ => E + R) :=
    (eventually_gt_atTop 0).mono fun t ht => species_bound E R _ (hy t ht) (hn t ht)
  obtain ⟨w,_,hw⟩ := hcompact.exists_mapClusterPt_of_frequently hmem.frequently
  obtain ⟨hw',ht⟩ := hpos w hw
  have uniq (x) (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R]) :
      x = w := by
    rcases hmg.eq_or_lt with h | h
    · subst m
      exact closed_unique k E R hk x w hx hw' tx ht
    have hr' : w 4 + w 5 + w 6 + w 7 = R := congrFun ht 1
    have hR : 0 < R := by linarith [hw'.1 4,hw'.1 5,hw'.1 6,hw'.1 7]
    exact (Growth.unique_equilibrium hk h hE hR).unique hx hw'
  exact ⟨w,hw',ht,hcompact.tendsto_nhds_of_unique_mapClusterPt hmem
    (fun x _ hx => uniq x (hpos x hx).1 (hpos x hx).2),uniq⟩

end LeanTheory.CRN.Design.Phase
