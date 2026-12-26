/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenReturnPair

/-! # Global stability when transfer is slower than ADP release -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}
variable {s δ D : ℝ}



/-- Dilution leaves at least seven quarters of productive competition. -/
theorem return_load (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (ha : 2 ≤ Sensor.ratio k) : 1.75 ≤ loadRatio k m := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  norm_num [envz_field] at h₃ h₅
  have ht : 8 * y 2 ≤ y 6 + y 7 := by
    linarith only [he,hp,hr,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  have hf : 8 * m ≤ k 4 := by
    apply le_of_mul_le_mul_right _ (hy.1 2)
    linarith only [h₃,h₅,GrowingPair.flux hy,mul_le_mul_of_nonneg_left ht hm.le,
      mul_pos hm (add_pos (hy.1 3) (hy.1 5)),mul_pos (hk 10) (hy.1 7)]
  unfold Sensor.ratio at ha
  unfold loadRatio
  rw [le_div_iff₀ (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))] at ha
  rw [le_div_iff₀ (mul_pos (hk 1) (add_pos (add_pos (hk 3) (hk 4)) hm))]
  linarith only [ha,mul_le_mul_of_nonneg_left hf (hk 1).le,mul_pos (hk 1) (hk 3),
    mul_pos (hk 1) hm]

/-- At effective donor exit below ADP release, the
competition-weighted ADP occupancy is bounded by the donor pool. -/
theorem BalanceRow.return_amount (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hg : donorExit k m (y 4) ≤ k 0) :
    n * y 0 ≤ y 3 + y 5 := by
  have h₀ := hy.2 0
  have h₂ := hy.2 2
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  have h₇ := hy.2 7
  norm_num [envz_field] at h₀ h₂ h₃ h₅ h₇
  have he : donorExit k m (y 4) = j * (k 5 * y 4) := by
    apply (div_eq_iff (add_pos (add_pos (add_pos (mul_pos (hk 5) (hy.1 4)) (hk 6))
      (hk 7)) hm).ne').mpr
    linarith only [congrArg (fun t => t * (k 5 * y 4)) q.je]
  have hi : n * ((k 0 + m) * y 0 + m * y 7) =
      (donorExit k m (y 4) + m) * (y 3 + y 5) := by
    rw [he]
    linarith only [congrArg (fun t => n*t) h₀,congrArg (fun t => n*t) h₇,
      congrArg (fun t => γ*t) h₂,congrArg (fun t => t*y 1) q.hn,
      congrArg (fun t => t*y 2) q.hg,h₃,h₅,congrArg (fun t => j*t) h₅,
      congrArg (fun t => t*y 5) q.je]
  apply le_of_mul_le_mul_left _ (add_pos (hk 0) hm)
  have hu := add_pos (hy.1 3) (hy.1 5)
  linarith only [hi,mul_le_mul_of_nonneg_right hg hu.le,mul_pos hm hu,
    mul_pos (mul_pos q.hn₀ hm) (hy.1 7)]

/-- On each side of the transfer split the same weighted stock estimate holds. -/
theorem BalanceRow.return_control (q : BalanceRow k m E y (loadRatio k m) γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hp : ∀ x ∈ S, x 3 ≤ E) {V : ℝ} (hv : ∀ x ∈ S, |x 4 - y 4| ≤ V)
    (hW : E * V / y 4 ≤ D) (hY : M 3 ≤ 2 * D)
    (ha : k 0 ≤ k 3 + k 4) (hg : donorExit k m (y 4) ≤ k 0)
    (hr : 35 * E ≤ R) (hl : 0.24 * R ≤ y 6 + y 7) (hh : y 7 ≤ 0.0625 * y 0)
    (hn : 1.75 ≤ loadRatio k m) (hD : 0 < D) (hV : E * M 4 ≤ y 4 * D) :
    M 0 < D ∧ M 6 ≤ 0.28 * D ∧
      ∀ x ∈ S, |γ * obs y 2 x - loadRatio k m * obs y 0 x| ≤ 4 * D := by
  let n := loadRatio k m
  have hn₀ : 0 < n := q.hn₀
  have hn₁ : 1.75 ≤ n := hn
  have h₀ : (1+n) * (M 0 - M 6) ≤ 2 * D := by
    rcases le_total (0.4 * k 0) (donorExit k m (y 4)) with hg'|hg'
    · exact q.exit_stock hk hm hy hS h ha (by positivity)
        (fun _ hx => q.return_cost hk hm hy hS h hp hv hW hY ha hg' hg hx)
    have hc : k 7 * M 5 ≤ donorExit k m (y 4) * (M 3 + E * V / y 4) :=
      (free_input hk hm hy hS h hp hv).1
    have hg₀ : 0 < donorExit k m (y 4) :=
      div_pos (mul_pos (hk 7) (mul_pos (hk 5) (hy.1 4)))
        (add_pos (add_pos (add_pos (mul_pos (hk 5) (hy.1 4)) (hk 6)) (hk 7)) hm)
    have hi : n * (M 0 - M 6) ≤ 1.2 * D := by
      apply le_of_mul_le_mul_left _ (add_pos (hk 0) hm)
      unfold n
      linarith only [return_stock hk hm hy hS h ha,hc,mul_le_mul_of_nonneg_left hY hg₀.le,
        mul_le_mul_of_nonneg_left hW hg₀.le,mul_le_mul_of_nonneg_right hg' hD.le,mul_pos hm hD]
    rcases le_total (M 0) (M 6) with hx|hx
    · linarith only [hx,hi,hD]
    linarith only [hi,hD,mul_le_mul_of_nonneg_right hn₁ (sub_nonneg.mpr hx)]
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hy₀ : (1+n) * y 0 ≤ E := by
    unfold n
    linarith only [q.return_amount hk hm hy hg,he,hy.1 1,hy.1 2,hy.1 7]
  have hv₀ : (1+n) * y 0 * M 4 ≤ R * (0.76 * D) := by
    linarith only [hV,mul_le_mul_of_nonneg_right hy₀ (h 4).pos,
      mul_le_mul_of_nonneg_right (show y 4 ≤ 0.76 * R by linarith only [ht,hl,hy.1 5]) hD.le]
  have hH := turnover_removal hk hm hy hS h hr hl hh (add_pos zero_lt_one hn₀)
    (by positivity : 0 ≤ 2 * D) h₀ hv₀ (by positivity)
  refine ⟨?_,?_,?_⟩
  · by_contra! hx
    linarith only [h₀,hH,hx,hD,mul_le_mul_of_nonneg_right hn₁ (h 0).pos]
  · linarith only [hH,hD,mul_le_mul_of_nonneg_right hn₁ (h 6).pos]
  have hZ : n * (M 0 - M 6) ≤ 2 * D := by
    rcases le_total (M 0) (M 6) with hx|hx
    · linarith only [mul_le_mul_of_nonneg_left hx hn₀.le,hD]
    linarith only [h₀,hx]
  intro x hx
  have hi := q.stock_contrast hk hm hy hS h ha hZ (by positivity) x hx
  unfold n at *
  linarith only [hi,hH,hD,(h 6).pos]

/-- No nucleotide competition or throughput bound is needed if the rate
of transfer per donor does not exceed ADP release. -/
theorem return_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R)
    (hh : y 7 ≤ 0.0625 * y 0)
    (hg : donorExit k m (y 4) ≤ k 0) :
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
    obtain ⟨hx,hH,hc⟩ := q.return_control hk hm hy hS hu h₃ hv₀ hW hY ha hg hr hp hh hn hD hV
    have hw : E * (U 4 + U 5) / y 4 < D := by
      rw [div_lt_iff₀ (hy.1 4)]
      have hv' := q.general_peak hk hm hy hS hu (D := D) (J := 7 * D)
        (W := 4 * D - loadRatio k m * U 6) (by linarith only [hD])
        (fun z hz => by linarith only [hc z hz]) (by linarith only [hY,hD])
        (by linarith only [hC,hD]) (by linarith only [hH,hD])
        (by linarith only [hT,hD]) (by linarith only [hD])
      have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
        congrFun (equilibrium_totals hm y hy.2) 0
      have hi : 21 * E + 0.56 * δ * E < y 4 := by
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


/-- A sufficient rate test using only the catalytic transfer exit
instead of the free regulator concentration in the donor comparison. -/
theorem return_test (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R)
    (hc : k 8 * (0.30 * R) ≤ 0.0625 * (k 9 + k 10 + m))
    (hj : k 7 ≤ k 0) :
    Global k m E R := by
  have hg : donorExit k m (y 4) ≤ k 7 := by
    apply (div_le_iff₀ (add_pos (add_pos (add_pos (mul_pos (hk 5) (hy.1 4)) (hk 6))
      (hk 7)) hm)).mpr
    linarith only [mul_pos (hk 7) (hk 6),mul_pos (hk 7) (hk 7),mul_pos (hk 7) hm]
  apply return_global hk hm hE hy hr hp hp' _ (hg.trans hj)
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  apply le_of_mul_le_mul_left _ (add_pos (add_pos (hk 9) (hk 10)) hm)
  linarith only [h₇,mul_le_mul_of_nonneg_right hc (hy.1 0).le,
    mul_le_mul_of_nonneg_left hp' (mul_pos (hk 8) (hy.1 0)).le,
    mul_pos (mul_pos (hk 8) (hy.1 0)) (hy.1 7)]



/-- Each free or ATP-bound sensor state has amount u at steady state. -/
def transferState (u : ℝ) : State :=
  ![0.13,u,u,0.3635-2*u,25.05,0.5,9.4435,0.0065]

/-- Constant ADP release and bounded catalytic transfer with ATP
throughput inversely proportional to the nucleotide pool size. -/
def transferRates (u : ℝ) : Fin 11 → ℝ :=
  ![75,9.8865/u,2+31/u,1,31/u,(31.1365+2*u)/((0.3635-2*u)*25.05),1,
    60.273+4*u,(20.6995+2*u)/(0.13*9.4435),1,(20.6865+2*u)/0.0065]

/-- The supply comparison fails at arbitrarily large margins while
the transfer comparison holds at fixed competition. -/
theorem return_family {u : ℝ} (hu : 0 < u) (hu' : u ≤ 0.01) :
    let x := transferState u
    let k := transferRates u
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 x ∧ Global k 1 1 35 ∧
      k 0 = 75 ∧ k 7 ≤ k 0 ∧ 9.8865 * loadRatio k 1 = 31 ∧
      (3 < loadRatio k 1 ∧ loadRatio k 1 < 4) ∧
      x 6 + x 7 = 0.27 * 35 ∧ 2 * u * cycleRate k 1 = 31 ∧ k 10 * x 7 > 20 := by
  intro x k
  have hp : 0 < 0.3635-2*u := by linarith only [hu']
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> dsimp [k,transferRates] <;> positivity
  have hx : Growth.PositiveSteady k 1 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> dsimp [x,transferState] <;> positivity
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> dsimp [x,transferState,k,transferRates] <;>
      field_simp (disch := first | positivity | linarith only [hu,hu']) <;> ring
  have hf : k 4 * x 2 = 31 := div_mul_cancel₀ _ hu.ne'
  have hn : 9.8865 * loadRatio k 1 = 31 := by
    have he := (load_eq hk zero_lt_one hx).2.2.1
    rw [hf,show (k 0 + 1) * x 0 + 1 * x 7 = 9.8865 by
      norm_num [k,x,transferState,transferRates]] at he
    linarith only [he]
  have hc : 2 * u * cycleRate k 1 = 31 := by
    have he := cycle_balance hk zero_lt_one hx
    rw [hf,show x 1 + x 2 = 2*u by dsimp [x,transferState]; ring] at he
    linarith only [he]
  have hj : k 7 ≤ k 0 := by
    dsimp [k,transferRates]
    linarith only [hu']
  have hg : Global k 1 1 35 := by
    apply return_test hk zero_lt_one zero_lt_one hx _ _ _ _ hj
    all_goals norm_num [k,x,transferRates,transferState]
    linarith only [hu]
  refine ⟨hk,hx,hg,rfl,hj,hn,by constructor <;> linarith only [hn],by norm_num [x,transferState],
    hc,?_⟩
  dsimp [x,k,transferState,transferRates]
  rw [div_mul_cancel₀ _ (by norm_num)]
  linarith only [hu]

/-- No bound on the ratio of ATP throughput to ADP release is needed
along this family. -/
theorem return_unbounded (B : ℝ) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 0.01 ∧ Global (transferRates u) 1 1 35 ∧
      B * transferRates u 0 < cycleRate (transferRates u) 1 := by
  let u := 0.01/(1+|B|)
  have hu : 0 < u := by unfold u; positivity
  have he : u * (1+|B|) = 0.01 := div_mul_cancel₀ _ (by positivity)
  have hu' : u ≤ 0.01 := by linarith only [he,mul_nonneg hu.le (abs_nonneg B)]
  obtain ⟨_,_,hg,ha,_,_,_,_,hf,_⟩ := return_family hu hu'
  refine ⟨u,hu,hu',hg,?_⟩
  rw [ha]
  apply lt_of_mul_lt_mul_left _ hu.le
  linarith only [hf,he,hu,mul_le_mul_of_nonneg_left (le_abs_self B) hu.le]

end LeanTheory.CRN.Design.Critical.Driven
