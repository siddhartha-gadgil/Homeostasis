/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenScarce

/-! # Global convergence with arbitrary ADP partition at high competition -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}
variable {s δ D : ℝ}

/-- Keep the equilibrium fraction outside the ADP pool in both the
regulator input and the removal correction. -/
theorem BalanceRow.partition_stock (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hr : 35 * E ≤ R)
    (hp' : y 6 + y 7 ≤ 0.30 * R) (ho : 15 * m ≤ k 10)
    (hh : y 7 ≤ 0.01 * y 0) (hn : 300 * E ≤ n * y 0)
    (hB : 0 ≤ B) (hv : y 4 * B = M 4 + M 5)
    (hX : M 0 ≤ E * B) (hY : M 3 ≤ 2 * (E * B)) (hC : M 5 ≤ 3 * (E * B))
    (hj : j * M 5 ≤ 0.75 * (E * B))
    (hH : M 6 ≤ 0.064 * y 0 * B) :
    E * M 0 ≤ 0.85 * y 0 * outside y * B := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have ha := hy.1 0
  have ha' : y 0 ≤ E := by linarith only [he,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  let G := outside y
  have hG : 0 < G := add_pos (add_pos (add_pos (hy.1 1) (hy.1 2)) (hy.1 3)) (hy.1 5)
  have hn₀ := q.hn₀
  have hn' : 300 ≤ n := by
    apply le_of_mul_le_mul_right _ ha
    linarith only [ha',hn]
  have hP (v) (hv : v ∈ S) : v 3 ≤ 1.26 * G := by
    have hi := (q.cross_stock hk hm hE hy hS hr hp' ho hv).2 (by linarith only [hh,ha])
    apply le_of_mul_le_mul_left _ hn₀
    have hu : v 3 ≤ outside v := by
      unfold outside
      linarith only [hS.nonneg v hv 1,hS.nonneg v hv 2,hS.nonneg v hv 5]
    change n * outside v ≤ 1.254 * (1+n) * G at hi
    linarith only [hi,mul_le_mul_of_nonneg_right hn' hG.le,hG,
      mul_le_mul_of_nonneg_left hu hn₀.le]
  have hv₀ (v) (hv : v ∈ S) : |v 4 - y 4| ≤ M 4 + M 5 := by
    have ht' : v 4 + v 5 + v 6 + v 7 = R := congrFun (hS.totals v hv) 1
    have hi : v 4 - y 4 = -(obs y 4 v + obs y 5 v) := by
      norm_num [obs,Filters.read]
      linarith only [ht,ht']
    rw [hi,abs_neg]
    exact (abs_add_le _ _).trans (add_le_add ((h 4).bound v hv) ((h 5).bound v hv))
  let D := E * B
  let F := max (M 0) (1.26 * G * B)
  have hF : M 0 ≤ F := le_max_left _ _
  have hW : 1.26 * G * (M 4 + M 5) / y 4 ≤ F := by
    rw [mul_div_assoc,← hv,mul_div_cancel_left₀ _ (hy.1 4).ne']
    exact le_max_right _ _
  obtain ⟨hY',hC',hT'⟩ := energy_stock hk hm hy hS h hP hv₀ hF hW
  have hD : 0 ≤ D := mul_nonneg hE.le hB
  have h₆ : M 6 ≤ 0.4 * D := by
    unfold D
    linarith only [hH,mul_le_mul_of_nonneg_right ha' hB,mul_nonneg hE.le hB]
  obtain ⟨x,hx,hx'⟩ := (h 0).attained
  have hi := q.signed_mixed hk hm hy hS h
    (show M 3 ≤ 3 * D by unfold D; linarith only [hY,mul_nonneg hE.le hB]) hC
    (by linarith only [h₆,hD]) hP hx
  dsimp only at hi
  have hb := q.signed_band hk hm hE hy hS h hr hp' ho hX hY hC h₆ hj
  let K := θ * (M 3 + j * M 5) + (γ-l) * M 2
  have hK : K ≤ 8 * F := by
    unfold K
    linarith only [hT',hY',hC',mul_le_mul_of_nonneg_right q.t1 (h 3).pos,
      mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right q.ht q.j1).trans q.t1) (h 5).pos,
      mul_le_mul_of_nonneg_right q.g1 (h 2).pos,mul_nonneg q.hl (h 2).pos]
  have ht := abs_sub (mixed n γ θ j l x - mixed n γ θ j l y + n * obs y 0 x)
    (mixed n γ θ j l x - mixed n γ θ j l y)
  rw [add_sub_cancel_left,abs_mul,abs_of_pos hn₀,hx'] at ht
  let L := w + n * (k 0 + m)
  have hL : 0 < L := add_pos q.hw (mul_pos hn₀ (add_pos (hk 0) hm))
  have hmixed : L * E * (n * M 0 - 16 * F) ≤
      n * (E * n * k 0 * M 6 + 0.55 * w * 1.26 * G * D) := by
    apply le_of_mul_le_mul_left _ (hy.1 4)
    have hz : n * M 0 - 16 * F ≤ |mixed n γ θ j l x - mixed n γ θ j l y| - K := by
      unfold K at *
      linarith only [hK,ht,(q.split_cost h hx).1]
    have ha := mul_le_mul_of_nonneg_left hz (mul_pos (mul_pos (hy.1 4) hL) hE).le
    unfold K L D at *
    linarith only [mul_le_mul_of_nonneg_left hi hE.le,ha,
      mul_le_mul_of_nonneg_left hb (mul_pos (mul_pos hn₀ q.hw) hG).le]
  have hw : w * E ≤ L * (y 0 + y 7) := by
    have h₀ := q.stock (E := E) (R := R) y
    rw [show velocity k m E R y = 0 from funext hy.2,
      show mixed n γ θ j l 0 = 0 by simp [mixed]] at h₀
    unfold L
    linarith only [h₀,congrArg (fun t => w*t) he,mul_pos (mul_pos hn₀ (hk 0)) (hy.1 7)]
  have hw' : E * n * k 0 ≤ 1.02 * L * G := by
    have h₀ := q.stock (E := E) (R := R) y
    rw [show velocity k m E R y = 0 from funext hy.2,
      show mixed n γ θ j l 0 = 0 by simp [mixed]] at h₀
    have hi : y 7 ≤ 0.01 * E := by linarith only [hh,ha']
    unfold L G outside
    linarith only [h₀,congrArg (fun t => n*k 0*t) he,congrArg (fun t => n*m*t) he,
      mul_le_mul_of_nonneg_left hi (mul_pos hn₀ (hk 0)).le,mul_pos (mul_pos hn₀ hm) hE,
      mul_pos (mul_pos hn₀ (hk 0)) hE]
  have hZ : E * (n * M 0 - 16 * F) ≤ 0.766 * n * y 0 * G * B := by
    apply le_of_mul_le_mul_left _ hL
    unfold D at hmixed
    have hu := mul_le_mul_of_nonneg_right hw' (h 6).pos
    have hh' := mul_le_mul_of_nonneg_left hH (mul_pos hL hG).le
    have hv' := mul_le_mul_of_nonneg_right hw (mul_nonneg hG.le hB)
    have hk' := mul_le_mul_of_nonneg_left hh (mul_nonneg (mul_pos hL hG).le hB)
    linarith only [hmixed,mul_le_mul_of_nonneg_left hu hn₀.le,
      mul_le_mul_of_nonneg_left hh' hn₀.le,mul_le_mul_of_nonneg_left hv' hn₀.le,
      mul_le_mul_of_nonneg_left hk' hn₀.le,mul_nonneg
        (mul_pos (mul_pos (mul_pos hn₀ hL) ha) hG).le hB]
  change E * M 0 ≤ 0.85 * y 0 * G * B
  apply le_of_mul_le_mul_left _ hn₀
  unfold F at hZ
  rcases le_total (M 0) (1.26 * G * B) with h'|h'
  · rw [max_eq_right h'] at hZ
    linarith only [hZ,mul_le_mul_of_nonneg_right hn (mul_nonneg hG.le hB),
      mul_nonneg (mul_pos hE hG).le hB]
  rw [max_eq_left h'] at hZ
  linarith only [hZ,mul_le_mul_of_nonneg_right hn' (mul_nonneg hE.le (h 0).pos),
    mul_nonneg hE.le (h 0).pos,mul_nonneg (mul_pos (mul_pos hn₀ ha) hG).le hB]

/-- At high productive competition there is no requirement on the
free ADP fraction or on the split between the donor and nucleotide pools. -/
theorem partition_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R) (hh : y 7 ≤ 0.01 * y 0)
    (hn : 300 * E ≤ loadRatio k m * y 0) :
    Global k m E R := by
  rcases le_total (k 10) (15 * m) with ho|ho
  · exact Copy.Center.Facet.catalytic hk hm hE hy hr (by linarith only [hr,hp]) hp'
      (by linarith only [hh,hy.1 0]) (Or.inr ho)
  have heq : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have ha : y 0 ≤ E := by linarith only [heq,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  have hn₀ := (load_eq hk hm hy).1
  have hn' : 291 ≤ loadRatio k m := by
    apply le_of_mul_le_mul_right _ (hy.1 0)
    linarith only [ha,hn,hy.1 0]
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
  have hX : U 0 ≤ E * B := by
    have hi := stock_from_regulator hk hm hE hy hS hu hr hp hp'
      (by linarith only [hh,hy.1 0]) ho hn'
    rw [← hv'] at hi
    apply le_of_mul_le_mul_left _ (mul_pos hn₀ (hy.1 4))
    have hb : 0.95 * loadRatio k m * y 0 + 14.55 * E ≤ loadRatio k m * E := by
      linarith only [mul_le_mul_of_nonneg_right hn' hE.le,
        mul_le_mul_of_nonneg_left ha hn₀.le,mul_pos hn₀ hE]
    linarith only [hi,mul_le_mul_of_nonneg_right hb (mul_nonneg (hy.1 4).le hB)]
  have hW : E * (U 4 + U 5) / y 4 ≤ E * B := by rw [mul_div_assoc]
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
  have hj := q.donor_quarter hk hm hy hS hu h₃ hv₀ hW hY
  obtain ⟨h₀,h₆,hl⟩ := q.scarce_bounds hk hm hE hy hS hu hr hp hp' ho hh (by linarith only [hn,hE])
    hB hv' hX hY hC hj hT
  have hzero : U 6 = 0 := by
    rcases hB.eq_or_lt with he|he
    · rw [← he,mul_zero] at h₆
      exact le_antisymm h₆ (hu 6).pos
    have hs := q.partition_stock hk hm hE hy hS hu hr hp' ho hh hn hB hv' hX hY hC hj h₆
    let c := 0.85 * y 0 / E
    have hc : c ≤ 1 := (div_le_one hE).mpr (by linarith only [ha,hE])
    have hc' : c * E = 0.85 * y 0 := div_mul_cancel₀ _ hE.ne'
    have hG : U 0 ≤ c * outside y * B := by
      apply le_of_mul_le_mul_left _ hE
      linarith only [hs,congrArg (fun t => t * outside y * B) hc']
    have hA : U 0 + U 6 ≤ (1.02 - c) * y 0 * B := by
      apply le_of_mul_le_mul_left _ hE
      unfold outside at hs
      linarith only [hs,mul_le_mul_of_nonneg_left h₆ hE.le,
        congrArg (fun t => t * y 0 * B) hc',congrArg (fun t => t * y 0 * B) heq,
        mul_pos (mul_pos (hy.1 0) (hy.1 7)) he,mul_pos (mul_pos hE (hy.1 0)) he]
    exact (q.shared_output hk hm hy hS hu hr hp' hc hG hA he hv' h₀ h₆ hY hC hj hl).elim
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


/-- Bound both residence times from the rates and regulator abundance. -/
theorem partition_test (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hlow : 0.24 * R ≤ y 6 + y 7)
    (hp : y 6 + y 7 ≤ 0.30 * R)
    (hc : k 8 * (0.30 * R) ≤ 0.01 * (k 9 + k 10 + m))
    (hd : 303 * (1 / loadRatio k m + (k 0 + m) / cycleRate k m +
      (k 0 + m) / (m + donorExit k m (0.67 * R))) ≤ 1) :
    Global k m E R := by
  have ht := equilibrium_totals hm y hy.2
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun ht 0
  have hr' : y 4 + y 5 + y 6 + y 7 = R := congrFun ht 1
  have hR : 0 < R := by linarith only [hr,hE]
  have hl : 0.67 * R ≤ y 4 := by
    linarith only [hr,hr',he,hp,hE,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  have h₇ := hy.2 7
  norm_num [envz_field] at h₃ h₅ h₇
  have hh : y 7 ≤ 0.01 * y 0 := by
    apply le_of_mul_le_mul_left _ (add_pos (add_pos (hk 9) (hk 10)) hm)
    linarith only [h₇,mul_le_mul_of_nonneg_right hc (hy.1 0).le,
      mul_le_mul_of_nonneg_left hp (mul_pos (hk 8) (hy.1 0)).le,
      mul_pos (mul_pos (hk 8) (hy.1 0)) (hy.1 7)]
  apply partition_global hk hm hE hy hr hlow hp hh
  let L := k 5 * y 4 + k 6 + k 7 + m
  let g := k 7 * (k 5 * y 4) / L
  have hL : 0 < L := add_pos (add_pos (add_pos (mul_pos (hk 5) (hy.1 4)) (hk 6)) (hk 7)) hm
  have hg : 0 < g := div_pos (mul_pos (hk 7) (mul_pos (hk 5) (hy.1 4))) hL
  have hg' : k 7 * (k 5 * (0.67 * R)) / (k 5 * (0.67 * R) + k 6 + k 7 + m) ≤ g := by
    unfold g
    rw [div_le_div_iff₀ (add_pos (add_pos (add_pos
      (mul_pos (hk 5) (mul_pos (by norm_num) hR)) (hk 6)) (hk 7)) hm) hL]
    unfold L
    linarith only [mul_le_mul_of_nonneg_left hl (mul_pos (mul_pos (hk 7) (hk 5))
      (add_pos (add_pos (hk 6) (hk 7)) hm)).le]
  have hi : g * (y 3 + y 5) = k 7 * y 5 := by
    unfold g
    rw [div_mul_eq_mul_div,div_eq_iff hL.ne']
    unfold L
    linarith only [congrArg (fun t => k 7 * t) h₅]
  have hj : (m + g) * (y 3 + y 5) = k 4 * y 2 := by linarith only [hi,h₃,h₅]
  let n := loadRatio k m
  have hn : 0 < n := (load_eq hk hm hy).1
  have ha := hy.1 0
  have hi' : k 4 * y 2 ≤ 1.01 * n * y 0 * (k 0 + m) := by
    have hz : k 4 * y 2 = n * ((k 0 + m) * y 0 + m * y 7) := (load_eq hk hm hy).2.2.1
    linarith only [hz,mul_le_mul_of_nonneg_left hh (mul_pos hn hm).le,
      mul_pos (mul_pos hn (hk 0)) ha]
  have htime (u d : ℝ) (hu : d * u ≤ k 4 * y 2) (hd : 0 < d) :
      u ≤ 1.01 * n * y 0 * ((k 0 + m) / d) := by
    rw [← mul_div_assoc,le_div_iff₀ hd]
    linarith only [hu,hi']
  have hS := htime _ _ (cycle_balance hk hm hy).le (cycle_positive hk hm)
  have hU : (m + donorExit k m (0.67 * R)) * (y 3 + y 5) ≤ k 4 * y 2 := by
    unfold donorExit
    linarith only [hj,mul_le_mul_of_nonneg_right hg' (add_pos (hy.1 3) (hy.1 5)).le]
  have hd₀ : 0 < m + donorExit k m (0.67 * R) := by
    have hr₀ : 0 < 0.67 * R := by positivity
    exact add_pos hm (div_pos (mul_pos (hk 7) (mul_pos (hk 5) hr₀))
      (add_pos (add_pos (add_pos (mul_pos (hk 5) hr₀) (hk 6)) (hk 7)) hm))
  have hx : 1.01 * n * y 0 * (1/n) = 1.01 * y 0 := by field_simp
  unfold n at *
  linarith only [hx,he,hh,hS,htime _ _ hU hd₀,
    mul_le_mul_of_nonneg_left hd (mul_pos hn ha).le]

/-- A half-occupied sensor at 27 percent phosphorylated regulator.
The kinetic comparisons hold at fixed totals. -/
theorem partition_example :
    ∃ (k : Fin 11 → ℝ) (y : State), (∀ i, 0 < k i) ∧
      Growth.PositiveSteady k 1 1 35 y ∧ Global k 1 1 35 ∧
      y 0 = 0.5 ∧ y 6 + y 7 = 0.27 * 35 ∧ k 0 = 1 ∧
      1000 < loadRatio k 1 ∧ 4000 < cycleRate k 1 ∧ 4000 < donorExit k 1 (y 4) := by
  let y : State := ![0.5,0.096,0.1,0.1,25.35,0.2,9.446,0.004]
  let k : Fin 11 → ℝ := ![1,1.004/0.096,1500.2/0.096,1,15000,1500.1/(0.1*25.35),1,
    1499.7/0.2,1490.258/(0.5*9.446),1,1490.25/0.004]
  have hk : ∀ i, 0 < k i := by intro i; fin_cases i <;> norm_num [k]
  have hy : Growth.PositiveSteady k 1 1 35 y := by
    constructor
    · intro i; fin_cases i <;> norm_num [y]
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> norm_num [k,y]
  refine ⟨k,y,hk,hy,?_,?_⟩
  · apply partition_test hk zero_lt_one zero_lt_one hy
    all_goals norm_num [k,y,loadRatio,cycleRate,donorExit]
  norm_num [k,y,loadRatio,cycleRate,donorExit]

end LeanTheory.CRN.Design.Critical.Driven
