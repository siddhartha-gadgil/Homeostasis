/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZADPStock
public import LeanTheory.Design.EnvZPoolDistance

/-! # Measured-pool stability with small ADP occupancy -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Filters

open Phase Sensor Set

variable {k : Fin 11 → ℝ} {m E R f : ℝ} {x : State}

theorem stationary_core (hx : Growth.PositiveSteady k m E R x)
    (tx : envzCons x = ![E, R]) : Core k m E R {x} := by
  refine ⟨isCompact_singleton,?_,?_,?_⟩
  · rintro _ rfl
    exact tx
  · rintro _ rfl
    exact fun i => (hx.1 i).le
  intro u h
  have he : u = x := h
  subst u
  refine ⟨fun _ => x,rfl,fun _ => rfl,?_⟩
  intro t
  rw [show velocity k m E R x = 0 from funext hx.2]
  exact hasDerivAt_const _ _

theorem stock_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x)
    (hR : 30 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (l : Potential (freeze k x hk hx.1) (k 10))
    (hw : E + (l.a + l.extra) * (min 1 (2 * adpFraction k m R) * E) ≤ 11 * R / 150) :
    Global k m E R := by
  have hr : 0 < R := by linarith
  have tx := equilibrium_totals hm x hx.2
  have hX := stationary_core hx tx
  obtain ⟨ρ,a,b,N,B,hρ,h₀,h₁,ha,hb,hn,hN,hB,hs⟩ :=
    measured_numbers k m E R f x hE hx tx hR hf hf₀ hf₁ 0 le_rfl (by norm_num)
  have hbound : 11 * R / 150 ≤ B := by unfold poolWidth at hB; linarith
  have hu : 0 ≤ l.a + l.extra := add_nonneg (l.bounds (hk 10).le).1 (le_max_left _ _)
  have width : Width l x E B := by
    rcases le_total 1 (2 * adpFraction k m R) with h|h
    · rw [min_eq_left h] at hw
      exact Or.inl (by linarith only [hw,hbound])
    rw [min_eq_right h] at hw
    right; left; left
    linarith only [hw,hbound,mul_le_mul_of_nonneg_left
      (adp_stock hk hm.le hr hX (show x ∈ ({x} : Set State) from rfl)) hu]
  have upper {S : Set State} (hS : Core k m E R S) (u : State) (hu' : u ∈ S) :
      -E ≤ l.L u ∧ l.L u ≤ -E + B := by
    refine ⟨(l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le) u
      (hS.nonneg u hu') (hS.totals u hu')).1,?_⟩
    rcases le_total 1 (2 * adpFraction k m R) with h|h
    · rw [min_eq_left h] at hw
      linarith only [hw,hbound,(l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le)
        u (hS.nonneg u hu') (hS.totals u hu')).2.1]
    rw [min_eq_right h] at hw
    linarith only [hw,hbound,hE,hR,stock_range l (hk 10).le hk hm.le hr hS hu']
  apply global_of_attractor hk hm hE hr x hx
  intro S hS _
  apply gain_core_width k m E R ρ x hk hm.le hE hr hx tx l hρ h₀ h₁ a b N ha hb hn hN
    B width hs S hS.compact (fun u h => ⟨hS.totals u h,hS.nonneg u h⟩)
    (fun he => (hm.ne' he).elim) _ (by linarith) (-E) (upper hX x rfl) (upper hS)
  intro u h
  obtain ⟨g,hg,hcl,hd⟩ := hS.lift u h
  exact ⟨⟨g,continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt⟩,hg,hcl,
    fun t => hasDerivAt_pi.mp (hd t)⟩


/-- A bound on turnover from both the growth balance and chemical residence times. -/
def stockRate (k : Fin 11 → ℝ) (m E R f : ℝ) :=
  min (loadRate m E R f) (ceiling (k 2) (k 3) (k 4) (k 7))

def stockTest (k : Fin 11 → ℝ) (m E R f : ℝ) : Prop :=
  let d := stockRate k m E R f
  let w := (k 10 + d) / (k 9 + k 10)
  let u := min (Sensor.ratio k) ((d + k 8 * (f * R) * w) / k 0) + max 0 (w - 1)
  E + u * (min 1 (2 * adpFraction k m R) * E) ≤ 11 * R / 150

theorem stock_test_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x)
    (hR : 30 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (h : stockTest k m E R f) : Global k m E R := by
  have hr : 0 < R := by linarith
  have tx := equilibrium_totals hm x hx.2
  let q := freeze k x hk hx.1
  let d := stockRate k m E R f
  let H := k 8 * (f * R)
  let w := (k 10 + d) / q.K
  let L := (d + H * w) / q.A
  let Z := min 1 (2 * adpFraction k m R) * E
  have hz : x 0 + x 7 ≤ Z := by
    have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun tx 0
    have ha := adp_stock hk hm.le hr (stationary_core hx tx) (show x ∈ ({x} : Set State) from rfl)
    unfold Z
    rw [min_mul_of_nonneg _ _ hE.le]
    exact le_min (by linarith [hx.1 1,hx.1 2,hx.1 3,hx.1 5]) (by linarith [hx.1 0,hx.1 7])
  have hz₀ := (add_pos (hx.1 0) (hx.1 7)).le.trans hz
  have hν : 0 < ceiling q.C q.D q.F q.J :=
    div_pos (mul_pos (mul_pos q.hC q.hF) q.hJ)
      (add_pos (mul_pos (add_pos (add_pos q.hC q.hD) q.hF) q.hJ) (mul_pos q.hC q.hF))
  have hd : 0 ≤ d := le_min (div_nonneg (mul_nonneg hm.le
    (by linarith only [hf,hE,hx.1 6,hx.1 7])) hE.le) hν.le
  have hH : q.H ≤ H := mul_le_mul_of_nonneg_left
    (show x 6 ≤ f * R by linarith [hx.1 7]) (hk 8).le
  have upper (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ d) :
      q.H * ((k 10 + u) / q.K) ≤ H * w :=
    mul_le_mul hH (div_le_div_of_nonneg_right (add_le_add le_rfl hu') q.hK.le)
      (div_nonneg (add_nonneg (hk 10).le hu) q.hK.le) (q.hH.le.trans hH)
  change E + (min (competition q) L + max 0 (w - 1)) * Z ≤ 11 * R / 150 at h
  have hn : Nonempty (Potential q (k 10)) := by
    rcases le_total (competition q) L with ha|ha
    · apply occupied_potential k m E R x hk hm.le hx
      rw [min_eq_left ha] at h
      have hα := div_pos (mul_pos q.hC q.hF) (mul_pos q.hB (add_pos q.hD q.hF))
      have ht : competition q * (x 0 + x 7) ≤ competition q * Z :=
        mul_le_mul_of_nonneg_left hz hα.le
      change competition q * (x 0 + x 7) ≤ _
      linarith only [ht,h,hf,mul_le_mul_of_nonneg_right hf₀ hr.le,hz,hx.1 0,
        mul_nonneg (le_max_left (0 : ℝ) (w - 1)) hz₀,hR,hE,
        show x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E from congrFun tx 0,
        hx.1 1,hx.1 2,hx.1 3,hx.1 5]
    apply potential_exists
    have hc := (div_le_iff₀ q.hA).mp ha
    have hu := upper 0 le_rfl hd
    rw [add_zero] at hu
    linarith only [hc,hu,hd]
  obtain ⟨l⟩ := hn
  have hl := (l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le) x
    (fun i => (hx.1 i).le) tx).1
  have hb : l.rate ≤ d := by
    refine le_min ((le_div_iff₀ hE).mpr ?_) (branch_budget l (hk 10).le).2.1
    rw [potential_rate k m E R x hk hx l tx]
    exact mul_le_mul_of_nonneg_left (by unfold Potential.W; linarith [hx.1 7]) hm.le
  apply stock_global hk hm hE hx hR hf hf₀ hf₁ l
  apply le_trans _ h
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add
    (le_min (l.bounds (hk 10).le).2.1 ?_) (max_le_max le_rfl
      (sub_le_sub (div_le_div_of_nonneg_right (add_le_add le_rfl hb) q.hK.le) le_rfl))) hz₀)
  apply (le_div_iff₀ q.hA).mpr
  rw [mul_comm,l.adp]
  exact add_le_add hb (upper _ l.nonneg hb)

end LeanTheory.CRN.Design.Critical.Filters
