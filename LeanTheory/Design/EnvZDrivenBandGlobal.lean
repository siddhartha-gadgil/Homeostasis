/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenCoincident

/-! # Global convergence at low removal occupancy for all competition ratios -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}
variable {s δ D : ℝ}

/-- Removal gain at one quarter percent occupancy relative to free ADP stock. -/
theorem band_removal (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7) (hh : y 7 ≤ 0.0025 * y 0)
    {b : ℝ} (hb : 0 < b)
    (hd : 0 ≤ D) (ht : b * (M 0 - M 6) ≤ D) (hv : b * y 0 * M 4 ≤ R * B) (hB : 0 ≤ B) :
    b * M 6 ≤ 0.0106 * (D + B) := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hE : 0 < E := by linarith only [he,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  have hR : 0 < R := by linarith only [hE,hr]
  let Q := k 9 + k 10 + m
  have hQ : 0 < Q := add_pos (add_pos (hk 9) (hk 10)) hm
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  have hkR : k 8 * R ≤ 0.0106 * Q := by
    have hy₆ : 0.236 * R ≤ y 6 := by
      linarith only [hr,hp,hh,he,hE,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
    apply le_of_mul_le_mul_right _ (hy.1 0)
    have hi := mul_le_mul_of_nonneg_left hh hQ.le
    unfold Q at hi ⊢
    linarith only [hi,h₇,mul_le_mul_of_nonneg_left hy₆ (mul_pos (hk 8) (hy.1 0)).le,
      mul_pos (mul_pos (hk 8) hR) (hy.1 0)]
  obtain ⟨x,hx,u,hb₀,hu,heq⟩ := oriented hm hy hS h 6
  norm_num [rhs,hu] at heq
  have hrx : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  have hxR : x 6 ≤ R := by
    linarith only [hrx,hS.nonneg x hx 4,hS.nonneg x hx 5,hS.nonneg x hx 7]
  have hu' : b * (u 0 - M 6) ≤ D := by
    linarith only [ht,mul_le_mul_of_nonneg_left (hb₀ 0).2 hb.le]
  have hov : b * y 0 * u 4 ≤ R * B := by
    linarith only [hv,mul_le_mul_of_nonneg_left (hb₀ 4).2 (mul_pos hb (hy.1 0)).le]
  apply le_of_mul_le_mul_left _ hQ
  have hi := mul_le_mul_of_nonneg_right hkR (add_nonneg hd hB)
  unfold Q at hi ⊢
  linarith only [hi,congrArg (fun t => b * t) heq,
    mul_le_mul_of_nonneg_left hu' (mul_nonneg (hk 8).le (hS.nonneg x hx 6)),
    mul_le_mul_of_nonneg_left hxR (mul_nonneg (hk 8).le hd),
    mul_le_mul_of_nonneg_left hov (hk 8).le,mul_nonneg
      (mul_pos (mul_pos hb (hk 8)) (hy.1 0)).le (h 6).pos]



/-- The abundance and stimulated output band require just one additional
occupancy test, independent of the nucleotide and transfer rates. -/
theorem one_percent_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R) (hocc : y 7 ≤ 0.01 * y 0) :
    Global k m E R := by
  have hh : y 7 ≤ 0.0625 * y 0 := by linarith only [hocc,hy.1 0]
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
  rcases le_total (5 * loadRatio k m * E) R with hn|hn
  · exact competition_global hk hm hE hy hr hp hp' hh hn
  have hn : 7 ≤ loadRatio k m := by
    apply le_of_mul_le_mul_right _ hE
    linarith only [hn,hr]
  obtain ⟨γ,θ,j,l,w,β,s,δ,q⟩ := balanced_exists hk hm hy
  have hR : 0 < R := by linarith only [hr,hE]
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  apply global_of_attractor hk hm hE hR y hy
  intro S hS _ v hv
  obtain ⟨M,h⟩ := peaks_exist hS ⟨v,hv⟩ y
  obtain ⟨U,hu⟩ := peaks hS ⟨v,hv⟩ y
  let B := (U 4 + U 5) / y 4
  have hB : 0 ≤ B := div_nonneg (add_nonneg (hu 4).pos (hu 5).pos) (hy.1 4).le
  have hv' : y 4 * B = U 4 + U 5 := mul_div_cancel₀ _ (hy.1 4).ne'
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
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hstock : U 0 ≤ E * (U 4 + U 5) / y 4 := by
    by_contra! hstock
    have hD : 0 < D := lt_of_lt_of_le
      (show 0 < U 0 by
        have hi := mul_nonneg hE.le hB
        rw [mul_div_assoc] at hstock
        exact hi.trans_lt hstock) hX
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
    exact hx.not_ge (max_le le_rfl hstock.le)
  have hd : D = E * B := by
    unfold D B
    rw [max_eq_right hstock,mul_div_assoc]
  rw [hd] at hX hY hC hT hW
  have hj := q.donor_quarter hk hm hy hS hu h₃ hv₀ hW hY
  have hn₀ := q.hn₀
  have h₀ := hy.1 0
  have ha' : y 0 ≤ E := by linarith only [he,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  have hvn : y 0 * U 4 ≤ R * (0.76 * y 0 * B) := by
    linarith only [congrArg (fun t => y 0*t) hv',mul_nonneg h₀.le (hu 5).pos,
      mul_le_mul_of_nonneg_right (show y 4 ≤ 0.76 * R by linarith only [hp,ht,hy.1 5])
        (mul_nonneg h₀.le hB)]
  have h₆ : U 6 ≤ 0.08 * (E * B) := by
    have hi := scarce_removal hk hm hy hS hu hr hp hocc zero_lt_one
      (show 0 ≤ E * B by positivity) (by linarith only [hX,(hu 6).pos])
      (show 1 * y 0 * U 4 ≤ R * (0.76 * y 0 * B) by linarith only [hvn]) (by positivity)
    linarith only [hi,mul_le_mul_of_nonneg_right ha' hB,mul_nonneg hE.le hB]
  have hgap : loadRatio k m * (U 0 - U 6) ≤
      (0.585 * loadRatio k m * y 0 + 11.5 * E) * B := by
    have hi := q.stock_gap hk hm hE hy hS hu hr hp' ho hh hX hY hC
      (by linarith only [h₆,mul_nonneg hE.le hB]) hj hT
    apply le_of_mul_le_mul_left _ hE
    linarith only [hi]
  have hrem : loadRatio k m * U 6 ≤ 0.064 * loadRatio k m * y 0 * B + 0.5 * E * B := by
    have hi := scarce_removal hk hm hy hS hu hr hp hocc hn₀ (by positivity) hgap
      (show loadRatio k m * y 0 * U 4 ≤ R * (0.76 * loadRatio k m * y 0 * B) by
        linarith only [mul_le_mul_of_nonneg_left hvn hn₀.le]) (by positivity)
    linarith only [hi,mul_nonneg hE.le hB,mul_nonneg (mul_pos hn₀ h₀).le hB]
  have hcap : B ≤ 1.2 := by
    obtain ⟨x,hx,hx'⟩ := (hu 4).attained
    obtain ⟨z,hz,hz'⟩ := (hu 5).attained
    have tx : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
    have tz : z 0 + z 1 + z 2 + z 3 + z 5 + z 7 = E := congrFun (hS.totals z hz) 0
    have nx := hS.nonneg x hx
    have nz := hS.nonneg z hz
    have h₄ : U 4 ≤ 0.76 * R := by
      rw [← hx']
      norm_num [obs,Filters.read]
      rw [abs_le]
      constructor <;> linarith only [hp,hp',hr,hE,tx,nx 4,nx 5,nx 6,nx 7]
    have h₅ : U 5 ≤ E := by
      rw [← hz']
      norm_num [obs,Filters.read]
      rw [abs_le]
      constructor <;> linarith only [tz,he,nz 0,nz 1,nz 2,nz 3,nz 5,nz 7,
        hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
    apply le_of_mul_le_mul_left _ (hy.1 4)
    linarith only [h₄,h₅,hv',ht,hp',he,hr,hE,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]
  have hzero : U 6 = 0 := by
    rcases hB.eq_or_lt with he|he
    · rw [← he,mul_zero,mul_zero] at h₆
      exact le_antisymm h₆ (hu 6).pos
    exact (q.reserve_output hk hm hy hS hu hr hp' ho (by linarith only [hocc,hy.1 0])
      hn hT hcap he hv' hX hrem h₆ hY hC hj).elim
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


/-- The abundance and stimulated output band require just one additional
occupancy test, independent of the nucleotide and transfer rates. -/
theorem band_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R) (hocc : y 7 ≤ 0.0025 * y 0) :
    Global k m E R := by
  exact one_percent_global hk hm hE hy hr hp hp' (by linarith only [hocc,hy.1 0])

/-- A kinetic version using the maximum possible free output in the
stimulated equilibrium band. -/
theorem one_percent_test (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R)
    (hc : 30 * k 8 * R ≤ k 9 + k 10 + m) :
    Global k m E R := by
  apply one_percent_global hk hm hE hy hr hp hp'
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  apply le_of_mul_le_mul_left _ (add_pos (add_pos (hk 9) (hk 10)) hm)
  linarith only [h₇,mul_le_mul_of_nonneg_right hc (hy.1 0).le,
    mul_le_mul_of_nonneg_left hp' (mul_pos (hk 8) (hy.1 0)).le,
    mul_pos (mul_pos (hk 8) (hy.1 0)) (hy.1 7)]

/-- A kinetic version using the maximum possible free output in the
stimulated equilibrium band. -/
theorem band_test (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R)
    (hc : 120 * k 8 * R ≤ k 9 + k 10 + m) :
    Global k m E R := by
  apply band_global hk hm hE hy hr hp hp'
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  apply le_of_mul_le_mul_left _ (add_pos (add_pos (hk 9) (hk 10)) hm)
  linarith only [h₇,mul_le_mul_of_nonneg_right hc (hy.1 0).le,
    mul_le_mul_of_nonneg_left hp' (mul_pos (hk 8) (hy.1 0)).le,
    mul_pos (mul_pos (hk 8) (hy.1 0)) (hy.1 7)]

/-- Intermediate competition at half ADP occupancy with equal orders
of magnitude of dilution loss and catalytic removal. -/
theorem band_example :
    ∃ (k : Fin 11 → ℝ) (y : State), (∀ i, 0 < k i) ∧
      Growth.PositiveSteady k 1 1 35 y ∧ Global k 1 1 35 ∧
      y 0 = 0.5 ∧ y 6 + y 7 = 0.27 * 35 ∧ k 0 = 1 ∧
      loadRatio k 1 = 20 ∧ k 10 * y 7 = 10.27 ∧
      120 * k 8 * 35 ≤ k 9 + k 10 + 1 ∧
      90 < cycleRate k 1 ∧ 60 < donorExit k 1 (y 4) := by
  let y : State := ![0.5,0.099,0.1,0.1,25.35,0.2,9.449,0.001]
  let k : Fin 11 → ℝ := ![1,1.001/0.099,20.22/0.099,1,200.2,20.12/(0.1*25.35),1,
    19.72/0.2,10.272/(0.5*9.449),1,10.27/0.001]
  have hk : ∀ i, 0 < k i := by intro i; fin_cases i <;> norm_num [k]
  have hy : Growth.PositiveSteady k 1 1 35 y := by
    constructor
    · intro i; fin_cases i <;> norm_num [y]
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> norm_num [k,y]
  refine ⟨k,y,hk,hy,?_,?_⟩
  · apply band_test hk zero_lt_one zero_lt_one hy
    all_goals norm_num [k,y]
  norm_num [k,y,loadRatio,cycleRate,donorExit]

/-- Intermediate competition at half ADP occupancy with equal orders
of magnitude of dilution loss and catalytic removal. -/
theorem one_percent_example :
    ∃ (k : Fin 11 → ℝ) (y : State), (∀ i, 0 < k i) ∧
      Growth.PositiveSteady k 1 1 35 y ∧ Global k 1 1 35 ∧
      y 0 = 0.5 ∧ y 6 + y 7 = 0.27 * 35 ∧ k 0 = 1 ∧
      loadRatio k 1 = 20 ∧ k 10 * y 7 = 10.33 ∧
      0.0025 * y 0 < y 7 ∧ 30 * k 8 * 35 ≤ k 9 + k 10 + 1 ∧
      90 < cycleRate k 1 ∧ 60 < donorExit k 1 (y 4) := by
  let y : State := ![0.5,0.096,0.1,0.1,25.35,0.2,9.446,0.004]
  let k : Fin 11 → ℝ := ![1,1.004/0.096,20.28/0.096,1,200.8,20.18/(0.1*25.35),1,
    19.78/0.2,10.338/(0.5*9.446),1,10.33/0.004]
  have hk : ∀ i, 0 < k i := by intro i; fin_cases i <;> norm_num [k]
  have hy : Growth.PositiveSteady k 1 1 35 y := by
    constructor
    · intro i; fin_cases i <;> norm_num [y]
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> norm_num [k,y]
  refine ⟨k,y,hk,hy,?_,?_⟩
  · apply one_percent_test hk zero_lt_one zero_lt_one hy
    all_goals norm_num [k,y]
  norm_num [k,y,loadRatio,cycleRate,donorExit]

end LeanTheory.CRN.Design.Critical.Driven
