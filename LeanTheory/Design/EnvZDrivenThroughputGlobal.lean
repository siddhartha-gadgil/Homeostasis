/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenThroughput

/-! # Global convergence under a diluted cycle throughput test -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}
variable {s δ D : ℝ}


/-- At moderate competition use the removal peak as a radius. -/
theorem throughput_moderate (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R)
    (hh : y 7 ≤ 0.0625 * y 0)
    (ha : k 3 + k 4 ≤ k 0) (hn : loadRatio k m ≤ 7) :
    Global k m E R := by
  rcases le_total (k 10) (15 * m) with ho|ho
  · exact Copy.Center.Facet.catalytic hk hm hE hy hr (by linarith only [hr,hp]) hp'
      (by linarith only [hh,hy.1 0]) (Or.inr ho)
  rcases le_total (Sensor.ratio k) 2 with hα|hα
  · exact Copy.Center.Facet.catalytic hk hm hE hy hr (by linarith only [hr,hp]) hp'
      (by linarith only [hh,hy.1 0]) (Or.inl hα)
  have hn' := load_lower hk hm hy hr hp hα
  obtain ⟨γ,θ,j,l,w,β,s,δ,q⟩ := balanced_exists hk hm hy
  have hR : 0 < R := by linarith only [hr,hE]
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  apply global_of_attractor hk hm hE hR y hy
  intro S hS _ v hv
  obtain ⟨M,h⟩ := peaks_exist hS ⟨v,hv⟩ y
  obtain ⟨U,hu⟩ := peaks hS ⟨v,hv⟩ y
  let D := max (U 6) (E * (U 4 + U 5) / y 4)
  have hX : U 6 ≤ D := le_max_left _ _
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
  obtain ⟨hY,hC⟩ := coupled_stock hk hm hy hS hu h₃ hv₀ ha hX hW
  have hD : D ≤ 0 := by
    by_contra! hD
    have hV : E * U 4 ≤ 0.76 * R * D := by
      have h₄ : y 4 ≤ 0.76 * R := by linarith only [ht,hp,hy.1 5]
      linarith only [(div_le_iff₀ (hy.1 4)).mp hW,mul_le_mul_of_nonneg_right h₄ hD.le,
        mul_nonneg hE.le (hu 5).pos]
    have hm₀ : ∃ J H : ℝ, 7 ≤ J ∧ U 6 ≤ H * D ∧
        (1 + loadRatio k m) * U 6 + 6 * D ≤ J * D ∧
        (8 + 2 * J) * E + 2 * H * δ * E < y 4 := by
      have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
        congrFun (equilibrium_totals hm y hy.2) 0
      have hδ := q.weight_cap hk hm hE hy hr hp' ho
      rcases le_total (loadRatio k m) 3.6 with hc|hc
      · have hb := q.fast_complex hk hm hy hS hu hr hp ha hh
          (fun _ h => q.small_cap hk hm hE hy hS hr hp' ho hc h) hD hY hV
        refine ⟨7.02,0.38,by norm_num,?_,?_,?_⟩
        · linarith only [hb,mul_le_mul_of_nonneg_right hn' (hu 6).pos,hD]
        · linarith only [hb,hD]
        · linarith only [hδ,ht,hp',hr,hE,he,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]
      have hb := q.fast_complex hk hm hy hS hu hr hp ha hh
        (fun _ h => q.free_cap hk hm hE hy hS hr hp' ho hn h) hD hY hV
      refine ⟨7.18,0.26,by norm_num,?_,?_,?_⟩
      · linarith only [hb,mul_le_mul_of_nonneg_right hc (hu 6).pos,hD]
      · linarith only [hb,hD]
      · linarith only [hδ,ht,hp',hr,hE,he,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]
    obtain ⟨J,H,hJ,hH,hb,hi⟩ := hm₀
    have hx : U 6 < D := by
      have hb' := q.fast_complex hk hm hy hS hu hr hp ha hh
        (fun _ h => q.free_cap hk hm hE hy hS hr hp' ho hn h) hD hY hV
      linarith only [hb',mul_le_mul_of_nonneg_right hn' (hu 6).pos,hD]
    have hw : E * (U 4 + U 5) / y 4 < D := by
      rw [div_lt_iff₀ (hy.1 4)]
      have hv' := q.output_peak hk hm hy hS hu (mul_le_mul_of_nonneg_right hJ hD.le) ha hY hC hX hb
      linarith only [mul_lt_mul_of_pos_right hi hD,
        mul_le_mul_of_nonneg_left hH (mul_nonneg hE.le q.hd),
        mul_le_mul_of_nonneg_left hv' hE.le,mul_le_mul_of_nonneg_left hC hE.le]
    exact (lt_irrefl D) (max_lt hx hw)
  have hzero : U 6 = 0 := le_antisymm (hX.trans hD) (hu 6).pos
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



/-- ADP departure including dilution need only match three quarters
of the effective cycle rate including dilution. -/
theorem throughput_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R)
    (hh : y 7 ≤ 0.0625 * y 0)
    (hf : 3 * cycleRate k m ≤ 4 * k 0 + m) :
    Global k m E R := by
  rcases le_total (k 10) (15 * m) with ho|ho
  · exact Copy.Center.Facet.catalytic hk hm hE hy hr (by linarith only [hr,hp]) hp'
      (by linarith only [hh,hy.1 0]) (Or.inr ho)
  rcases le_total (Sensor.ratio k) 2 with hα|hα
  · exact Copy.Center.Facet.catalytic hk hm hE hy hr (by linarith only [hr,hp]) hp'
      (by linarith only [hh,hy.1 0]) (Or.inl hα)
  by_cases hmid : k 3 + k 4 ≤ k 0 ∧ loadRatio k m ≤ 7
  · exact throughput_moderate hk hm hE hy hr hp hp' hh hmid.1 hmid.2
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
    have hcontrol : U 0 < D ∧ U 6 ≤ 0.28 * D ∧
        ∀ z ∈ S, |γ * obs y 2 z - loadRatio k m * obs y 0 z| ≤ 4.1 * D := by
      rcases le_total (k 0) (k 3 + k 4) with ha|ha
      · obtain ⟨hx,hH,hc⟩ := q.throughput_slow hk hm hy hS hu hr hp hh ha hf hα hD hX hV hY
        exact ⟨hx,hH,fun z hz => (hc z hz).trans (by linarith only [hD])⟩
      exact q.throughput_fast hk hm hy hS hu hr hp hh ha
        (le_of_not_ge fun h => hmid ⟨ha,h⟩) hD hV hY
    obtain ⟨hx,hH,hc⟩ := hcontrol
    have hw : E * (U 4 + U 5) / y 4 < D := by
      rw [div_lt_iff₀ (hy.1 4)]
      have hv' := q.general_peak hk hm hy hS hu (D := D) (J := 7.1 * D)
        (W := 4.1 * D - loadRatio k m * U 6) (by linarith only [hD])
        (fun z hz => by linarith only [hc z hz]) (by linarith only [hY,hD])
        (by linarith only [hC,hD]) (by linarith only [hH,hD])
        (by linarith only [hT,hD]) (by linarith only [hD])
      have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
        congrFun (equilibrium_totals hm y hy.2) 0
      have hi : 21.2 * E + 0.56 * δ * E < y 4 := by
        linarith only [q.weight_cap hk hm hE hy hr hp' ho,ht,hp',hr,hE,he,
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

/-- Replace the removal occupancy by a kinetic comparison at the
largest permitted total phosphorylated output. -/
theorem throughput_test (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R)
    (hc : k 8 * (0.30 * R) ≤ 0.0625 * (k 9 + k 10 + m))
    (ha : 3 * cycleRate k m ≤ 4 * k 0 + m) :
    Global k m E R := by
  apply throughput_global hk hm hE hy hr hp hp' _ ha
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  apply le_of_mul_le_mul_left _ (add_pos (add_pos (hk 9) (hk 10)) hm)
  linarith only [h₇,mul_le_mul_of_nonneg_right hc (hy.1 0).le,
    mul_le_mul_of_nonneg_left hp' (mul_pos (hk 8) (hy.1 0)).le,
    mul_pos (mul_pos (hk 8) (hy.1 0)) (hy.1 7)]


/-- A steady sensor with release slower than effective throughput and
one seventeenth of the ADP stock in the removal complex. -/
theorem throughput_example :
    ∃ (k : Fin 11 → ℝ) (x : State), (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 x ∧
      Global k 1 1 35 ∧ x 6 + x 7 = 0.27 * 35 ∧ 16 * x 7 = x 0 ∧
      k 0 = 75 ∧ cycleRate k 1 = 100 ∧ k 4 = 200 ∧ 3 < loadRatio k 1 ∧
      2 < Sensor.ratio k ∧ k 10 * x 7 > 50 := by
  let x : State := ![0.2,0.3,0.3,0.0875,25.45,0.1,9.4375,0.0125]
  let k : Fin 11 → ℝ := ![75,15.2125/0.3,202,1,200,60.0125/(0.0875*25.45),
    1,598.125,50.3875/(0.2*9.4375),1,50.3625/0.0125]
  have hk : ∀ i, 0 < k i := by intro i; fin_cases i <;> norm_num [k]
  have hx : Growth.PositiveSteady k 1 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> norm_num [x]
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> norm_num [x,k]
  have hg : Global k 1 1 35 := by
    apply throughput_global hk zero_lt_one zero_lt_one hx <;> norm_num [x,k,cycleRate]
  refine ⟨k,x,hk,hx,hg,?_⟩
  norm_num [k,x,cycleRate,loadRatio,Sensor.ratio]

end LeanTheory.CRN.Design.Critical.Driven
