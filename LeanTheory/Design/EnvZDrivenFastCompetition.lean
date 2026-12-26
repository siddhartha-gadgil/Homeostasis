/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenSeries

/-! # A competition criterion with no bound on the speed of transfer -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}
variable {s δ D : ℝ}

/-- Interpolation keeps the nucleotide contrast intact. -/
theorem BalanceRow.weighted_correction (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) {J : ℝ}
    (h : ∀ i, Peak S (obs y i) (M i)) {x : State} (hx : x ∈ S)
    (hc : |obs y 3 x + (γ * obs y 2 x - n * obs y 0 x)| ≤ J)
    (hY : M 3 ≤ 2 * D) (hC : M 5 ≤ 3 * D) (hT : M 2 ≤ 3 * D) :
    |balancedRow n γ θ j l β s δ x - balancedRow n γ θ j l β s δ y - obs y 4 x| ≤
      s * (5 * D) + (1-s) * J + δ * M 6 := by
  have hD : 0 ≤ D := by linarith only [(h 3).pos,hY]
  have h₃ := ((h 3).bound x hx).trans hY
  have h₅ := ((h 5).bound x hx).trans hC
  have h₂ := ((h 2).bound x hx).trans hT
  have hl : l ≤ 1 - θ := by
    apply le_of_mul_le_mul_right _ (hk 4)
    linarith only [q.wt,q.hw,mul_nonneg q.hl (hk 3).le,mul_nonneg q.hl hm.le]
  have hL : |l * obs y 2 x| ≤ (1-θ) * (3 * D) := by
    rw [abs_mul,abs_of_nonneg q.hl]
    exact mul_le_mul hl h₂ (abs_nonneg _) (sub_nonneg.mpr q.t1)
  have hv : |(1-θ) * obs y 3 x + θ * j * obs y 5 x + l * obs y 2 x| ≤ 5 * D := by
    have hi := (abs_add_le _ _).trans (add_le_add (abs_add_le ((1-θ)*obs y 3 x)
      (θ*j*obs y 5 x)) hL)
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr q.t1),abs_mul (θ*j),
      abs_of_nonneg (mul_nonneg q.ht q.hj)] at hi
    linarith only [hi,mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr q.t1),
      mul_le_mul_of_nonneg_left h₅ (mul_nonneg q.ht q.hj),
      mul_le_mul_of_nonneg_left q.j1 (mul_nonneg q.ht hD),
      mul_nonneg q.ht hD]
  have he : balancedRow n γ θ j l β s δ x - balancedRow n γ θ j l β s δ y - obs y 4 x =
      s * ((1-θ)*obs y 3 x + θ*j*obs y 5 x + l*obs y 2 x) +
      (1-s) * (obs y 3 x + (γ*obs y 2 x - n*obs y 0 x)) - δ*obs y 6 x := by
    norm_num [balancedRow,residual,mixed,obs,Filters.read]
    ring
  rw [he]
  apply (abs_sub _ _).trans
  apply add_le_add _ (by rw [abs_mul,abs_of_nonneg q.hd]
                         exact mul_le_mul_of_nonneg_left ((h 6).bound x hx) q.hd)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg q.hs,abs_mul,abs_of_nonneg (sub_nonneg.mpr q.s1)]
  linarith only [mul_le_mul_of_nonneg_left hv q.hs,
    mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr q.s1)]


/-- A peak of the combined observable controls the output peak. -/
theorem BalanceRow.weighted_peak (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    {J : ℝ}
    (hc : ∀ x ∈ S, |obs y 3 x + (γ * obs y 2 x - n * obs y 0 x)| ≤ J)
    (hY : M 3 ≤ 2 * D) (hC : M 5 ≤ 3 * D) (hH : M 6 ≤ D)
    (hT : M 2 ≤ 3 * D) :
    M 4 ≤ 3 * D + 2 * (s * (5 * D) + (1-s) * J) + 2 * δ * M 6 := by
  let L := balancedRow n γ θ j l β s δ
  obtain ⟨x,hx,hx'⟩ := (h 4).attained
  obtain ⟨u,hu,hu',hs⟩ := test_linear hS hx y L
      (by unfold L balancedRow residual mixed; fun_prop) (by
    intro g z h
    have h' := hasDerivAt_pi.mp h
    have hv := (((((h' 6).add (h' 7)).sub ((h' 7).const_mul β)).add
      (((h' 3).add (h' 5)).const_mul (1-θ))).add ((h' 5).const_mul (θ*j))).add
      ((h' 2).const_mul l)
    have hw := (((((h' 3).add (h' 5)).sub ((h' 5).const_mul j)).const_mul θ).add
      ((h' 2).const_mul (γ-l))).sub (((h' 0).add (h' 7)).const_mul n)
    exact (hv.add (hw.const_mul (1-s))).add ((h' 7).const_mul (β-δ)))
  have hD : 0 ≤ D := by linarith only [hY,(h 3).pos]
  have hv := q.stationary_bound hk hm hy hS h hu hs (D := 0.75 * D)
    (by linarith only [hD,hY]) (by linarith only [hC]) (by linarith only [hD,hH])
  have corr (v) (h' : v ∈ S) : |L v - L y - obs y 4 v| ≤ s * (5 * D) + (1-s) * J + δ * M 6 :=
    q.weighted_correction hk hm h h' (hc v h') hY hC hT
  have ax := abs_sub (L x - L y) (L x - L y - obs y 4 x)
  rw [sub_sub_cancel,hx'] at ax
  have au := abs_add_le (L u - L y - obs y 4 u) (obs y 4 u)
  rw [sub_add_cancel] at au
  linarith only [ax,au,hu',hv,corr x hx,corr u hu]

/-- Interpolation keeps the nucleotide contrast intact. -/
theorem BalanceRow.joint_correction (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) {J : ℝ} (hJ : 5 * D ≤ J)
    (h : ∀ i, Peak S (obs y i) (M i)) {x : State} (hx : x ∈ S)
    (hc : |obs y 3 x + (γ * obs y 2 x - n * obs y 0 x)| ≤ J)
    (hY : M 3 ≤ 2 * D) (hC : M 5 ≤ 3 * D) (hT : M 2 ≤ 3 * D) :
    |balancedRow n γ θ j l β s δ x - balancedRow n γ θ j l β s δ y - obs y 4 x| ≤
      J + δ * M 6 := by
  linarith only [q.weighted_correction hk hm h hx hc hY hC hT,
    mul_le_mul_of_nonneg_left hJ q.hs]

/-- A peak of the combined observable controls the output peak. -/
theorem BalanceRow.joint_peak (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    {J : ℝ} (hJ : 5 * D ≤ J)
    (hc : ∀ x ∈ S, |obs y 3 x + (γ * obs y 2 x - n * obs y 0 x)| ≤ J)
    (hY : M 3 ≤ 2 * D) (hC : M 5 ≤ 3 * D) (hH : M 6 ≤ D)
    (hT : M 2 ≤ 3 * D) :
    M 4 ≤ 3 * D + 2 * J + 2 * δ * M 6 := by
  linarith only [q.weighted_peak hk hm hy hS h hc hY hC hH hT,
    mul_le_mul_of_nonneg_left hJ q.hs]

/-- The two competition tests use a common stock and output comparison. -/
theorem competition_or_series (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R)
    (hh : y 7 ≤ 0.0625 * y 0)
    (hnR : 5 * (loadRatio k m - 4) * (k 4 * y 2 * E -
      m * (y 3 + y 5 + y 6 + y 7) * (y 1 + y 2 + y 3 + y 5)) ≤
      (R - 20 * E) * (k 4 * y 2) ∨
      8 * (k 4 * y 2) ≤ 9 * (k 0 + m) * (y 1 + y 2 + y 3 + y 5)) :
    Global k m E R := by
  rcases le_total (k 10) (15 * m) with ho|ho
  · exact Copy.Center.Facet.catalytic hk hm hE hy hr (by linarith only [hr,hp]) hp'
      (by linarith only [hh,hy.1 0]) (Or.inr ho)
  rcases le_total (k 3 + k 4) (k 0) with ha|ha
  · apply throughput_global hk hm hE hy hr hp hp' hh
    have hf : cycleRate k m ≤ k 4 := by
      apply (div_le_iff₀ (add_pos (add_pos (add_pos (hk 2) (hk 3)) (hk 4)) hm)).mpr
      linarith only [mul_pos (hk 4) (hk 3),mul_pos (hk 4) (hk 4),mul_pos (hk 4) hm]
    linarith only [hf,ha,hm,hk 3,hk 4]
  rcases le_total (Sensor.ratio k) 2 with hα|hα
  · exact Copy.Center.Facet.catalytic hk hm hE hy hr (by linarith only [hr,hp]) hp'
      (by linarith only [hh,hy.1 0]) (Or.inl hα)
  rcases le_total (donorExit k m (y 4)) (k 0) with hg|hg
  · exact return_global hk hm hE hy hr hp hp' hh hg
  have hn := return_load hk hm hy hr hp hα
  obtain ⟨γ,θ,j,l,w,β,s,δ,q⟩ := balanced_exists hk hm hy
  have hR : 0 < R := by linarith only [hr,hE]
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  apply global_of_attractor hk hm hE hR y hy
  intro S hS _ v hv
  obtain ⟨M,h⟩ := peaks_exist hS ⟨v,hv⟩ y
  obtain ⟨U,hu⟩ := peaks hS ⟨v,hv⟩ y
  let D := max (U 0) (E * (U 4 + U 5) / y 4)
  have hX : U 0 ≤ D := le_max_left _ _
  have hW : E * (U 4 + U 5) / y 4 ≤ D := le_max_right _ _
  have h₃ (x) (hx : x ∈ S) : x 3 ≤ E := by
    have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals x hx) 0
    have h₀ := hS.nonneg x hx
    linarith only [he,h₀ 0,h₀ 1,h₀ 2,h₀ 5,h₀ 7]
  have hv₀ (x) (hx : x ∈ S) : |x 4 - y 4| ≤ U 4 + U 5 := by
    have ht' : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
    have he : x 4 - y 4 = -(obs y 4 x + obs y 5 x) := by
      norm_num [obs,Filters.read]
      linarith only [ht,ht']
    rw [he,abs_neg]
    exact (abs_add_le _ _).trans (add_le_add ((hu 4).bound x hx) ((hu 5).bound x hx))
  obtain ⟨hY,hC,hT⟩ := energy_stock hk hm hy hS hu h₃ hv₀ hX hW
  have hD : D ≤ 0 := by
    by_contra! hD
    have hV : E * U 4 ≤ y 4 * D := by
      linarith only [(div_le_iff₀ (hy.1 4)).mp hW,mul_nonneg hE.le (hu 5).pos]
    have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
      congrFun (equilibrium_totals hm y hy.2) 0
    have hH : U 6 ≤ 0.4 * D := by
      by_contra! hh'
      have hv' : 1 * y 0 * U 4 ≤ R * (0.76 * D) := by
        have he' : y 0 ≤ E := by linarith only [he,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
        linarith only [hV,mul_le_mul_of_nonneg_right he' (hu 4).pos,
          mul_le_mul_of_nonneg_right (show y 4 ≤ 0.76 * R by linarith only [ht,hp,hy.1 5]) hD.le]
      have hi := turnover_removal hk hm hy hS hu hr hp hh zero_lt_one
        (by positivity : 0 ≤ 0.6 * D) (by linarith only [hX,hh']) hv' (by positivity)
      linarith only [hi,hh',hD]
    have h₀ : D ≤ loadRatio k m * (D - U 6) := by
      linarith only [mul_le_mul_of_nonneg_right hn
        (show 0 ≤ D - U 6 by linarith only [hH,hD]),hH,hD]
    have he' (x) (hx : x ∈ S) : x 3 * |x 4 - y 4| ≤ y 4 * D := by
      linarith only [mul_le_mul (h₃ x hx) (hv₀ x hx) (abs_nonneg _) hE.le,
        (div_le_iff₀ (hy.1 4)).mp hW]
    have hx : U 0 < D := by
      by_contra! h'
      have hi := le_antisymm hX h'
      rw [← hi] at h₀ he' hY hD
      exact (q.fast_stock hk hm hy hS hu ha hg he' hY hD).not_ge h₀
    have hw : E * (U 4 + U 5) / y 4 < D := by
      rw [div_lt_iff₀ (hy.1 4)]
      obtain ⟨c,hc,hv'⟩ : ∃ c : ℝ, 5 * c * E ≤ 5 * E + R ∧
          U 4 ≤ 3 * D + 2 * (c * D) + 2 * δ * U 6 := by
        rcases hnR with hnR | hseries
        · refine ⟨s * 5 + (1-s) * (1 + loadRatio k m),?_,?_⟩
          · have hi : s * E * (k 4 * y 2) =
                m * (y 3 + y 5 + y 6 + y 7) * (y 1 + y 2 + y 3 + y 5) := by
              rw [← q.total,← q.flux]
              ring
            rw [← hi] at hnR
            apply le_of_mul_le_mul_right _ (mul_pos (hk 4) (hy.1 2))
            linarith only [hnR]
          linarith only [q.weighted_peak hk hm hy hS hu (D := D)
            (q.fast_cost hk hm hy hS hu ha hg he' hY hX h₀)
            hY hC (by linarith only [hH,hD]) hT]
        refine ⟨8,by linarith only [hr],?_⟩
        have hL := add_pos (hk 0) hm
        have hw : 8 * w ≤ 9 * (k 0 + m) := by
          apply le_of_mul_le_mul_right _ (add_pos (add_pos (add_pos (hy.1 1) (hy.1 2))
            (hy.1 3)) (hy.1 5))
          linarith only [hseries,q.flux]
        have hs : loadRatio k m * (U 0 - U 6) ≤ 4.5 * D := by
          apply le_of_mul_le_mul_left _ hL
          linarith only [q.series_stock hk hm hy hS hu ha h₃ hv₀ hW hX hY,
            mul_le_mul_of_nonneg_right hw hD.le]
        have hna : loadRatio k m * y 0 ≤ 1.125 * E := by
          apply le_of_mul_le_mul_left _ hL
          linarith only [hseries,(load_eq hk hm hy).2.2.1,
            mul_pos (mul_pos q.hn₀ hm) (hy.1 7),
            mul_le_mul_of_nonneg_left (show y 1 + y 2 + y 3 + y 5 ≤ E by
              linarith only [he,hy.1 0,hy.1 7]) hL.le]
        have hvn : loadRatio k m * y 0 * U 4 ≤ R * (0.855 * D) := by
          linarith only [hV,mul_le_mul_of_nonneg_right hna (hu 4).pos,
            mul_le_mul_of_nonneg_right (show y 4 ≤ 0.76 * R by
              linarith only [hp,ht,hy.1 5]) hD.le]
        have hh' := turnover_removal hk hm hy hS hu hr hp hh q.hn₀
          (by positivity) hs hvn (by positivity)
        apply q.joint_peak hk hm hy hS hu (D := D) (J := 8 * D)
          (by linarith only [hD]) _ hY hC (by linarith only [hH,hD]) hT
        intro z hz
        apply (abs_add_le _ _).trans
        linarith only [(hu 3).bound z hz,hY,hD,hh',
          q.stock_contrast hk hm hy hS hu ha hs (by positivity) z hz]
      have hi : (6 + 2 * c) * E + 0.8 * δ * E < y 4 := by
        linarith only [hc,q.weight_cap hk hm hE hy hr hp' ho,ht,hp',hr,hE,he,
          hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]
      linarith only [mul_lt_mul_of_pos_right hi hD,
        mul_le_mul_of_nonneg_left hH (mul_nonneg hE.le q.hd),
        mul_le_mul_of_nonneg_left hv' hE.le,mul_le_mul_of_nonneg_left hC hE.le]
    exact (lt_irrefl D) (max_lt hx hw)
  have hzero : U 6 = 0 := by
    obtain ⟨x,hx,u,hb,hi,he⟩ := oriented hm hy hS hu 6
    norm_num [rhs,hi] at he
    have h₄ : U 4 ≤ 0 := by
      apply le_of_mul_le_mul_left _ hE
      linarith only [(div_le_iff₀ (hy.1 4)).mp (hW.trans hD),mul_nonneg hE.le (hu 5).pos]
    apply le_antisymm _ (hu 6).pos
    apply le_of_mul_le_mul_left _ (add_pos (add_pos (hk 9) (hk 10)) hm)
    have ha' : u 0 - U 6 ≤ 0 := by linarith only [(hb 0).2,hX,hD,(hu 6).pos]
    linarith only [he,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hk 8).le (hS.nonneg x hx 6)) ha',
      mul_nonpos_of_nonneg_of_nonpos (mul_pos (hk 8) (hy.1 0)).le ((hb 4).2.trans h₄),
      mul_nonneg (mul_pos (hk 8) (hy.1 0)).le (hu 6).pos]
  have hz : M 5 = 0 := by
    obtain ⟨x,hx,he⟩ := (h 5).attained
    exact le_antisymm (he.ge.trans (((hu 6).bound x hx).trans_eq hzero)) (h 5).pos
  obtain ⟨h₀,hz',ht',hv',hd⟩ := comparison hk hm hy hS h (recycle_bounds hk hm hy)
  rw [hz,mul_zero] at h₀ hz' ht' hv' hd
  apply recover hk hm hy hS hv
  intro i
  apply abs_nonpos_iff.mp
  apply ((h i).bound v hv).trans
  fin_cases i <;> norm_num <;> first | assumption | exact hz.le


/-- Discount competition by the dilution share of throughput times the fraction
of sensor outside the ADP stock. -/
theorem weighted_competition (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R)
    (hh : y 7 ≤ 0.0625 * y 0)
    (hnR : 5 * (loadRatio k m - 4) * (k 4 * y 2 * E -
      m * (y 3 + y 5 + y 6 + y 7) * (y 1 + y 2 + y 3 + y 5)) ≤
      (R - 20 * E) * (k 4 * y 2)) :
    Global k m E R := by
  exact competition_or_series hk hm hE hy hr hp hp' hh (Or.inl hnR)

/-- The total time spent in production and transfer suffices even with
arbitrarily strong competition. -/
theorem series_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R)
    (hh : y 7 ≤ 0.0625 * y 0)
    (hw : 8 * (k 4 * y 2) ≤ 9 * (k 0 + m) * (y 1 + y 2 + y 3 + y 5)) :
    Global k m E R :=
  competition_or_series hk hm hE hy hr hp hp' hh (Or.inr hw)

/-- The competition-weighted sensor stock can reach a fifth of total
regulator without an ordering between ADP release and either branch. -/
theorem competition_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R)
    (hh : y 7 ≤ 0.0625 * y 0)
    (hnR : 5 * loadRatio k m * E ≤ R) :
    Global k m E R := by
  apply weighted_competition hk hm hE hy hr hp hp' hh
  obtain ⟨γ,θ,j,l,w,β,s,δ,q⟩ := balanced_exists hk hm hy
  have hi : s * E * (k 4 * y 2) =
      m * (y 3 + y 5 + y 6 + y 7) * (y 1 + y 2 + y 3 + y 5) := by
    rw [← q.total,← q.flux]
    ring
  rw [← hi]
  have hf := mul_pos (hk 4) (hy.1 2)
  linarith only [mul_le_mul_of_nonneg_right hnR (mul_nonneg
    (sub_nonneg.mpr q.s1) hf.le),mul_nonneg (mul_nonneg q.hs hf.le)
      (show 0 ≤ R - 20 * E by linarith only [hr,hE])]

/-- Replace occupancy of the complex by a kinetic test. -/
theorem competition_test (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R)
    (hc : k 8 * (0.30 * R) ≤ 0.0625 * (k 9 + k 10 + m))
    (hnR : 5 * loadRatio k m * E ≤ R) :
    Global k m E R := by
  apply competition_global hk hm hE hy hr hp hp' _ hnR
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  apply le_of_mul_le_mul_left _ (add_pos (add_pos (hk 9) (hk 10)) hm)
  linarith only [h₇,mul_le_mul_of_nonneg_right hc (hy.1 0).le,
    mul_le_mul_of_nonneg_left hp' (mul_pos (hk 8) (hy.1 0)).le,
    mul_pos (mul_pos (hk 8) (hy.1 0)) (hy.1 7)]

/-- Equal small free sensor, ATP, free donor and transfer complex amounts. -/
def competitionState (u : ℝ) : State :=
  ![0.942-4*u,u,u,u,25.55-u,u,9.392,0.058]

/-- Both branches accelerate at fixed diluted competition and fixed phosphate supply. -/
def competitionRates (u : ℝ) : Fin 11 → ℝ :=
  ![(31/7-1+4*u)/(0.942-4*u),31/(7*u),2+31/u,1,31/u,31/(u*(25.55-u)),1,
    (31-2*u)/u,(21.666-2*u)/((0.942-4*u)*9.392),1,(21.55-2*u)/0.058]

/-- A simultaneous separation from both comparisons with ADP release. -/
theorem competition_family {u : ℝ} (hu : 0 < u) (hu' : u ≤ 0.003) :
    let x := competitionState u
    let k := competitionRates u
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 x ∧ Global k 1 1 35 ∧
      k 0 ≤ 4 ∧ loadRatio k 1 = 7 ∧ x 6 + x 7 = 0.27 * 35 ∧
      2 * u * cycleRate k 1 = 31 ∧ 2 * u * donorExit k 1 (x 4) = 31 - 2*u ∧
      1.06 * x 0 < 1 ∧ k 10 * x 7 > 20 ∧
      0.0625 * (k 9 + k 10 + 1) < k 8 * (0.30 * 35) := by
  intro x k
  have ha : 0 < 0.942-4*u := by linarith only [hu']
  have hr : 0 < 25.55-u := by linarith only [hu']
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> dsimp [k,competitionRates] <;>
      first | positivity | apply div_pos <;> first | positivity | linarith only [hu,hu']
  have hx : Growth.PositiveSteady k 1 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> dsimp [x,competitionState] <;> positivity
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> dsimp [x,competitionState,k,competitionRates] <;>
      field_simp (disch := first | positivity | linarith only [hu,hu']) <;> ring
  have hf : k 4 * x 2 = 31 := div_mul_cancel₀ _ hu.ne'
  have hn : loadRatio k 1 = 7 := by
    have he := (load_eq hk zero_lt_one hx).2.2.1
    have hi : (k 0 + 1) * x 0 + 1 * x 7 = 31/7 := by
      dsimp [x,k,competitionState,competitionRates]
      field_simp
      ring
    rw [hf,hi] at he
    linarith only [he]
  have hc : 2 * u * cycleRate k 1 = 31 := by
    have he := cycle_balance hk zero_lt_one hx
    rw [hf,show x 1 + x 2 = 2*u by dsimp [x,competitionState]; ring] at he
    linarith only [he]
  have hg : Global k 1 1 35 := by
    apply competition_global hk zero_lt_one zero_lt_one hx
    all_goals norm_num [x,competitionState,hn]
    linarith only [hu']
  refine ⟨hk,hx,hg,?_,hn,by norm_num [x,competitionState],hc,?_,?_,?_,?_⟩
  · dsimp [k,competitionRates]
    apply (div_le_iff₀ ha).mpr
    linarith only [hu']
  · have hl := add_pos (add_pos (add_pos (mul_pos (hk 5) (hx.1 4)) (hk 6)) (hk 7)) zero_lt_one
    unfold donorExit
    rw [← mul_div_assoc,div_eq_iff hl.ne']
    dsimp [x,k,competitionState,competitionRates]
    field_simp
    ring
  · dsimp [x,competitionState]
    linarith only [hu]
  · dsimp [x,k,competitionState,competitionRates]
    rw [div_mul_cancel₀ _ (by norm_num)]
    linarith only [hu']
  have h₇ := hx.2 7
  norm_num [envz_field] at h₇
  apply lt_of_mul_lt_mul_right _ (hx.1 7).le
  have hi : 0.0625 * (x 0 * x 6) < 0.30 * 35 * x 7 := by
    dsimp [x,competitionState]
    linarith only [hu]
  linarith only [h₇,mul_lt_mul_of_pos_left hi (hk 8)]

/-- No finite simultaneous upper bound on both branch rates relative to release. -/
theorem competition_unbounded (B : ℝ) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 0.003 ∧ Global (competitionRates u) 1 1 35 ∧
      B * competitionRates u 0 < min (cycleRate (competitionRates u) 1)
        (donorExit (competitionRates u) 1 (competitionState u 4)) := by
  let u := 0.003/(1+|B|)
  have hu : 0 < u := by unfold u; positivity
  have he : u * (1+|B|) = 0.003 := div_mul_cancel₀ _ (by positivity)
  have hu' : u ≤ 0.003 := by linarith only [he,mul_nonneg hu.le (abs_nonneg B)]
  obtain ⟨hk,_,hg,ha,_,_,hf,ht,_⟩ := competition_family hu hu'
  refine ⟨u,hu,hu',hg,lt_min ?_ ?_⟩
  all_goals
    apply lt_of_mul_lt_mul_left _ hu.le
    linarith only [hf,ht,he,hu,hu',mul_le_mul_of_nonneg_left
      (mul_le_mul (le_abs_self B) ha (hk 0).le (abs_nonneg B)) hu.le]

/-- At the nominal abundance ratio the competition can equal 35, with
both throughput and donor exit above the earlier release comparisons. -/
theorem weighted_example :
    ∃ (k : Fin 11 → ℝ) (y : State), (∀ i, 0 < k i) ∧
      Growth.PositiveSteady k 1 1 35 y ∧ Global k 1 1 35 ∧
      y 6 + y 7 = 0.27 * 35 ∧ 16 * y 7 ≤ y 0 ∧ loadRatio k 1 = 35 ∧
      4 * k 0 + 1 < 3 * cycleRate k 1 ∧ 4 * k 0 < 3 * donorExit k 1 (y 4) ∧
      k 7 * y 5 < 25 * k 10 * y 7 := by
  let y : State := ![0.035,0.213,0.25,0.25,25.3,0.25,9.448,0.002]
  let k : Fin 11 → ℝ := ![0.298/0.035-1,0.3/0.213,11/0.213,1,42,42/25.3,1,
    40,0.554/(0.035*9.448),1,275]
  have hk : ∀ i, 0 < k i := by intro i; fin_cases i <;> norm_num [k]
  have hy : Growth.PositiveSteady k 1 1 35 y := by
    constructor
    · intro i; fin_cases i <;> norm_num [y]
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> norm_num [k,y]
  refine ⟨k,y,hk,hy,?_,?_⟩
  · apply weighted_competition hk zero_lt_one zero_lt_one hy
    all_goals norm_num [k,y,loadRatio]
  norm_num [k,y,loadRatio,cycleRate,donorExit]

/-- The lower output bound limits available substrate and hence the
transfer rate used in the residence time test. -/
theorem series_test (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R)
    (hc : k 8 * (0.30 * R) ≤ 0.0625 * (k 9 + k 10 + m))
    (hw : 8 * cycleRate k m * (donorExit k m (0.76 * R) + m) ≤
      9 * (k 0 + m) * (cycleRate k m + (donorExit k m (0.76 * R) + m))) :
    Global k m E R := by
  apply series_global hk hm hE hy hr hp hp'
  · have h₇ := hy.2 7
    norm_num [envz_field] at h₇
    apply le_of_mul_le_mul_left _ (add_pos (add_pos (hk 9) (hk 10)) hm)
    linarith only [h₇,mul_le_mul_of_nonneg_right hc (hy.1 0).le,
      mul_le_mul_of_nonneg_left hp' (mul_pos (hk 8) (hy.1 0)).le,
      mul_pos (mul_pos (hk 8) (hy.1 0)) (hy.1 7)]
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hv : y 4 ≤ 0.76 * R := by linarith only [ht,hp,hy.1 5]
  have hL := add_pos (add_pos (add_pos (mul_pos (hk 5) ((hy.1 4).trans_le hv))
    (hk 6)) (hk 7)) hm
  let H := donorExit k m (0.76 * R) + m
  have hH : 0 < H := add_pos (div_pos (mul_pos (hk 7)
    (mul_pos (hk 5) ((hy.1 4).trans_le hv))) hL) hm
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  norm_num [envz_field] at h₃ h₅
  have hu : k 4 * y 2 ≤ H * (y 3 + y 5) := by
    unfold H donorExit
    rw [add_mul,div_mul_eq_mul_div,← sub_le_iff_le_add,le_div_iff₀ hL]
    linarith only [congrArg (fun t => (k 5 * (0.76 * R) + k 6 + k 7 + m) * t) h₃,
      congrArg (fun t => (k 5 * (0.76 * R) + k 6 + m) * t) h₅,
      mul_le_mul_of_nonneg_left hv (mul_pos (mul_pos (hk 7) (hk 5)) (hy.1 3)).le]
  have hf := cycle_positive hk hm
  apply le_of_mul_le_mul_left _ (add_pos hf hH)
  unfold H at *
  linarith only [mul_le_mul_of_nonneg_right hw
    (add_pos (add_pos (add_pos (hy.1 1) (hy.1 2)) (hy.1 3)) (hy.1 5)).le,
    mul_le_mul_of_nonneg_left hu hf.le,
    congrArg (fun t => (donorExit k m (0.76 * R) + m)*t) (cycle_balance hk hm hy)]

/-- Fixed donor and phosphate throughput with vanishing ADP stock. -/
def seriesState (u : ℝ) : State :=
  ![u,0.25-1.0625*u,0.25,0.25,25.3,0.25,9.45-0.0625*u,0.0625*u]

/-- Rates for the residence time example. -/
def seriesRates (u : ℝ) : Fin 11 → ℝ :=
  ![17,18.0625*u/(0.25-1.0625*u),20.5/(0.25-1.0625*u),1,80,80/25.3,1,78,
    (10.05+0.125*u)/(u*(9.45-0.0625*u)),1,10.05/(0.0625*u)]

/-- Competition is unbounded while both individual branch comparisons
fail and catalytic removal exceeds half the phosphate supply. -/
theorem series_family {u : ℝ} (hu : 0 < u) (hu' : u ≤ 0.01) :
    let x := seriesState u
    let k := seriesRates u
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 x ∧ Global k 1 1 35 ∧
      loadRatio k 1 * (18.0625 * u) = 20 ∧ x 6 + x 7 = 0.27 * 35 ∧
      k 0 = 17 ∧ 40 ≤ cycleRate k 1 ∧ donorExit k 1 (x 4) = 39 ∧
      10 < k 10 * x 7 := by
  intro x k
  have hz : 0 < 0.25-1.0625*u := by linarith only [hu']
  have hy : 0 < 9.45-0.0625*u := by linarith only [hu']
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> dsimp [k,seriesRates] <;> positivity
  have hx : Growth.PositiveSteady k 1 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> dsimp [x,seriesState] <;> positivity
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> dsimp [x,k,seriesState,seriesRates] <;>
      field_simp (disch := first | positivity | linarith only [hu,hu']) <;> ring
  refine ⟨hk,hx,?_,?_,?_,rfl,?_,?_,?_⟩
  · apply series_global hk zero_lt_one zero_lt_one hx
    all_goals norm_num [k,x,seriesRates,seriesState]
    linarith only [hu,hu']
  · have hi := (load_eq hk zero_lt_one hx).2.2.1
    have hi' : (k 0 + 1) * x 0 + 1 * x 7 = 18.0625 * u := by
      dsimp [k,x,seriesRates,seriesState]
      ring
    rw [← hi',← hi]
    norm_num [k,x,seriesRates,seriesState]
  · dsimp [x,seriesState]
    ring
  · apply le_of_mul_le_mul_right _ (add_pos (hx.1 1) (hx.1 2))
    rw [cycle_balance hk zero_lt_one hx]
    dsimp [k,x,seriesRates,seriesState]
    linarith only [hu]
  · norm_num [donorExit,k,x,seriesRates,seriesState]
  dsimp [k,x,seriesRates,seriesState]
  rw [div_mul_cancel₀ _ (by positivity)]
  norm_num

end LeanTheory.CRN.Design.Critical.Driven
