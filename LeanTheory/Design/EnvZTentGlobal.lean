/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZTentPath

/-! # A global exponential estimate on the physical class -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Tent

open Phase Sensor Set Filter
open scoped Topology

variable {k : Fin 11 → ℝ} {m E R a b D : ℝ} {y x : State} {q : Chain} {O : ℝ}
  {g : ℝ → State}

theorem distance (l : Potential q O) (ho : 0 ≤ O) (hK : O ≤ q.K)
    (hE : 0 < E) (hy : ∀ i, 0 < y i) (ht : envzCons y = ![E, R])
    (hx : envzCons x = ![E, R]) (hD : 0 ≤ D) (h : Tube l E D y x) :
    dist x y ≤ 2 * span l E * D := by
  have hs := span_pos l ho hE
  have h₀ := h.1.relative hE hD hy ht hx
  have h₁ := free_pools l ht hx (relative_window l ho hK hy ht hx hE hD h.1) h.2
  have hp := pos_pool hy
  have he : E ≤ 2 * span l E := by
    have ha := (l.bounds ho).1
    have hd : 0 ≤ l.extra := le_max_left _ _
    unfold span
    linarith only [hE,mul_nonneg ha hE.le,mul_nonneg hd hE.le]
  have hh (i) : |pool x i - pool y i| ≤ 2 * span l E * D := by
    rw [mul_comm _ D]
    apply (h₀ i).trans
    apply mul_le_mul_of_nonneg_left _ hD
    have hu := (mass_range hp (total ht) {i}).2
    simp only [mass,Finset.sum_singleton] at hu
    exact hu.trans he
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs,Pi.sub_apply]
  fin_cases i
  · exact hh 0
  · exact hh 1
  · exact hh 2
  · exact hh 3
  · rw [mul_assoc]; exact h₁.2
  · exact hh 4
  · rw [mul_assoc]; exact h₁.1
  exact hh 5

theorem cover (hE : 0 < E) (hy : ∀ i, 0 < y i) (ht : envzCons y = ![E, R]) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ x : State, (∀ i, 0 ≤ x i) → envzCons x = ![E, R] →
      Controlled E U y x := by
  obtain ⟨s,h⟩ := Finite.exists_max (fun t => E / cap E y t)
  refine ⟨max 1 (E / cap E y s),le_max_left _ _,?_⟩
  intro x hn hx t
  rcases (cap_bounds hE hy ht t).1.eq_or_lt with he|he
  · rw [trivial_cut hE hy ht hx he.symm,← he,mul_zero]
  have hp (i : Label) : 0 ≤ pool x i := by fin_cases i <;> exact hn _
  have hu : mass (pool x) t ≤ E := by
    rw [← total hx]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hp i)
  apply le_trans _ ((div_le_iff₀ he).mp ((h t).trans (le_max_right 1 _)))
  apply le_trans _ hu
  apply Finset.sum_le_sum
  intro i _
  have hi : pool (x-y) i = pool x i - pool y i := by fin_cases i <;> rfl
  rw [hi]
  exact sub_le_self _ (pos_pool hy i).le

def delay (B R m : ℝ) := Real.log ((R+B)/B) / m

theorem enter (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hy : Growth.PositiveSteady k m E R y) (l : Potential (freeze k y hk hy.1) (k 10))
    (p : Path k m E R a b g) (hd : b - a = delay (span l E) R m) :
    |l.W (g b) - l.W y| ≤ span l E := by
  have hs := span_pos l (hk 10).le hE
  have hp : 1 ≤ (R + span l E) / span l E := (le_div_iff₀ hs).mpr (by linarith)
  have hab : a ≤ b := sub_nonneg.mp (hd.ge.trans' (div_nonneg (Real.log_nonneg hp) hm.le))
  apply (entry hk hm hE hy l hab p).trans
  refine max_le le_rfl ?_
  rw [hd,delay,mul_div_cancel₀ _ hm.ne',Real.exp_neg,Real.exp_log (zero_lt_one.trans_le hp),
    ← div_eq_inv_mul,div_le_iff₀ (zero_lt_one.trans_le hp),mul_div_cancel₀ _ hs.ne']
  have ht := equilibrium_totals hm y hy.2
  have ha := p.totals a (left_mem_Icc.mpr hab)
  have hn := p.nn a (left_mem_Icc.mpr hab)
  have hr : y 4 + y 5 + y 6 + y 7 = R := congrFun ht 1
  have hr' : g a 4 + g a 5 + g a 6 + g a 7 = R := congrFun ha 1
  have hw := (window l (hk 10).le (le_add_of_nonneg_left (hk 9).le)
    (fun i => (hy.1 i).le) hn ht ha).1
  unfold Potential.W
  rw [abs_le] at hw ⊢
  constructor <;> linarith only [hr,hr',hw,hy.1 4,hy.1 5,hy.1 6,hy.1 7,hn 4,hn 5,hn 6,hn 7]


/-- A uniform transient followed by exponential relaxation in all eight coordinates. -/
theorem exponential (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hy : Growth.PositiveSteady k m E R y) (l : Potential (freeze k y hk hy.1) (k 10))
    (hc : 1024 * span l E ≤ min (y 4) (y 6)) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ a b : ℝ, a + delay (span l E) R m ≤ b →
      ∀ g, Path k m E R a b g →
      dist (g b) y ≤ 2 * span l E *
        (U * Real.exp (-(m / 256 * (b - (a + delay (span l E) R m))))) := by
  have ht := equilibrium_totals hm y hy.2
  obtain ⟨U,hu,h⟩ := cover hE hy.1 ht
  refine ⟨U,hu,?_⟩
  intro a b hb g p
  let c := a + delay (span l E) R m
  have hs := span_pos l (hk 10).le hE
  have ha : a ≤ c := le_add_of_nonneg_right (div_nonneg
    (Real.log_nonneg ((le_div_iff₀ hs).mpr (by linarith))) hm.le)
  have subpath (u v : ℝ) (hu : a ≤ u) (hv : v ≤ b) : Path k m E R u v g :=
    ⟨fun t ht => p.nn t (Icc_subset_Icc hu hv ht),
     fun t ht => p.totals t (Icc_subset_Icc hu hv ht),
     fun t ht => p.deriv t (Icc_subset_Icc hu hv ht)⟩
  have hw := enter hk hm hE hR hy l (subpath a c le_rfl hb) (add_sub_cancel_left _ _)
  have hi : c ∈ Icc a b := ⟨ha,hb⟩
  have hj := decay hk hm hE hy l hc hb (subpath c b ha le_rfl) (zero_le_one.trans hu)
    hw ⟨h _ (p.nn c hi) (p.totals c hi),hw.trans (le_mul_of_one_le_right hs.le hu)⟩
  exact distance l (hk 10).le (le_add_of_nonneg_left (hk 9).le) hE hy.1 ht
    (p.totals b ⟨ha.trans hb,le_rfl⟩) (mul_nonneg (zero_le_one.trans hu) (Real.exp_pos _).le) hj

theorem tent_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hy : Growth.PositiveSteady k m E R y) (l : Potential (freeze k y hk hy.1) (k 10))
    (hc : 1024 * span l E ≤ min (y 4) (y 6)) : Global k m E R := by
  obtain ⟨U,_,h⟩ := exponential hk hm hE hR hy l hc
  apply global_of_attractor hk hm hE hR y hy
  intro S hS _ x hx
  obtain ⟨g,hg,hi,hd⟩ := hS.lift x hx
  have he : Tendsto (fun t : ℝ => Real.exp (-(m / 256 * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < m / 256)))
  have hf := (he.const_mul U).const_mul (2 * span l E)
  rw [mul_zero,mul_zero] at hf
  apply dist_le_zero.mp
  apply ge_of_tendsto hf
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  let d := delay (span l E) R m
  have hp : Path k m E R (-t-d) 0 g :=
    ⟨fun s _ => hS.nonneg _ (hi s),fun s _ => hS.totals _ (hi s),fun s _ => hd s⟩
  simpa only [d,hg,sub_add_cancel,zero_sub,neg_neg] using
    h (-t-d) 0 (by rw [sub_add_cancel]; exact neg_nonpos.mpr ht) g hp


/-- Sufficient free-pool test involving only rates and equilibrium concentrations. -/
theorem abundant_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hy : Growth.PositiveSteady k m E R y)
    (hc : 1024 * ((2 + Sensor.ratio k +
      ceiling (k 2) (k 3) (k 4) (k 7) / (k 9 + k 10)) * E) ≤ min (y 4) (y 6)) :
    Global k m E R := by
  let q := freeze k y hk hy.1
  have hn : 0 ≤ Sensor.ratio k := div_nonneg (mul_pos (hk 2) (hk 4)).le
    (mul_pos (hk 1) (add_pos (hk 3) (hk 4))).le
  have hv : 0 ≤ ceiling q.C q.D q.F q.J / q.K := by
    have hc := q.hC
    have hd := q.hD
    have hf := q.hF
    have hj := q.hJ
    have hK := q.hK
    unfold ceiling
    positivity
  change 1024 * ((2 + Sensor.ratio k + ceiling q.C q.D q.F q.J / q.K) * E) ≤ _ at hc
  have hu : Sensor.ratio k * E ≤ y 6 := by
    linarith only [hc.trans (min_le_right _ _),mul_nonneg hn hE.le,mul_nonneg hv hE.le,hE]
  obtain ⟨l⟩ := equilibrium_potential k m E R y hk hm.le hy (equilibrium_totals hm y hy.2) hu
  apply tent_global hk hm hE hR hy l
  apply le_trans _ hc
  have hd := (l.extra_le (le_add_of_nonneg_left (hk 9).le)).trans
    (div_le_div_of_nonneg_right (branch_budget l (hk 10).le).2.1 q.hK.le)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (add_le_add (add_le_add le_rfl (l.bounds (hk 10).le).2.1) hd) hE.le) (by norm_num)

end LeanTheory.CRN.Design.Critical.Tent
