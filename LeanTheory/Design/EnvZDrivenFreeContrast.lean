/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenBandGlobal

/-! # Free donor and complex deviations in the same correction -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}
variable {s δ D : ℝ}

/-- The free donor and the transfer complex share a single error budget.
The forcing of the donor by ATP and the gain of the complex add to at
most the free donor damping after multiplication by the mixing weights. -/
theorem BalanceRow.free_contrast (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hp : ∀ x ∈ S, x 3 ≤ E) {V : ℝ} (hv : ∀ x ∈ S, |x 4 - y 4| ≤ V)
    (hW : E * V / y 4 ≤ D) (hX : M 0 ≤ D) (hY : M 3 ≤ 2 * D)
    {x : State} (hx : x ∈ S) :
    (1-θ) * |x 3 - y 3| + θ * M 5 ≤ (2+θ) * D := by
  have hD := (h 0).pos.trans hX
  let b := k 5 * y 4
  let H := b + k 6 + m
  have hb : 0 < b := mul_pos (hk 5) (hy.1 4)
  have hH : 0 < H := add_pos (add_pos hb (hk 6)) hm
  have h₀ := sub_nonneg.mpr q.t1
  obtain ⟨v,hv',hle,hs⟩ := test_linear hS hx y (fun u => u 3) (by fun_prop)
    (fun _ _ hh => hasDerivAt_pi.mp hh 3)
  have hi : H * (v 3 - y 3) = k 4 * obs y 2 v + k 6 * obs y 3 v -
      k 5 * v 3 * (v 4 - y 4) := by
    have hy' := hy.2 3
    norm_num [velocity,envz_field,H,b,obs,Filters.read] at hs hy' ⊢
    linarith only [hs,hy']
  have hc : H * |x 3 - y 3| ≤ k 4 * M 2 + k 6 * (2*D) + b * D := by
    have ht := (abs_sub _ _).trans (add_le_add_left
      (abs_add_le (k 4 * obs y 2 v) (k 6 * obs y 3 v)) |k 5 * v 3 * (v 4 - y 4)|)
    rw [← hi,abs_mul,abs_of_pos hH,abs_mul,abs_mul,abs_mul,
      abs_of_pos (hk 4),abs_of_pos (hk 6),abs_mul,abs_of_pos (hk 5),
      abs_of_nonneg (hS.nonneg v hv' 3)] at ht
    unfold b
    linarith only [ht,mul_le_mul_of_nonneg_left hle hH.le,
      mul_le_mul_of_nonneg_left ((h 2).bound v hv') (hk 4).le,
      mul_le_mul_of_nonneg_left (((h 3).bound v hv').trans hY) (hk 6).le,
      mul_le_mul_of_nonneg_left ((mul_le_mul (hp v hv') (hv v hv') (abs_nonneg _)
        ((hS.nonneg v hv' 3).trans (hp v hv'))).trans ((div_le_iff₀ (hy.1 4)).mp hW)) (hk 5).le]
  have hT : (1-θ)*k 4*M 2 ≤ w*(3*D) := by
    have ht := hy.2 2
    norm_num [envz_field] at ht
    have he : (1-θ)*k 4*y 2 = w*(y 1+y 2) := by
      linarith only [congrArg (fun t => l*t) ht,congrArg (fun t => y 1*t) q.wc,
        congrArg (fun t => y 2*t) q.wt]
    apply le_of_mul_le_mul_right _ (add_pos (hy.1 1) (hy.1 2))
    have ha := nucleotide_atp hk hm hy hS h
    rw [div_mul_eq_mul_div,le_div_iff₀ (add_pos (hy.1 1) (hy.1 2))] at ha
    linarith only [mul_le_mul_of_nonneg_left ha (mul_nonneg h₀ (hk 4).le),
      congrArg (fun t => t*(M 0+M 3)) he,
      mul_le_mul_of_nonneg_left (add_le_add hX hY) (mul_pos q.hw (add_pos (hy.1 1) (hy.1 2))).le]
  have hC : H * M 5 ≤ b * (1-j) * (3*D) := by
    have he := (free_input hk hm hy hS h hp hv).1
    rw [div_mul_eq_mul_div,le_div_iff₀ (add_pos (add_pos (add_pos hb (hk 6)) (hk 7)) hm)] at he
    apply le_of_mul_le_mul_left _ (add_pos (add_pos (add_pos hb (hk 6)) (hk 7)) hm)
    unfold H b at *
    linarith only [congrArg (fun t => 3*D*k 5*y 4*t) q.je,
      mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left
        (show k 7 * ((k 5*y 4+k 6+k 7+m)*M 5) ≤ k 7 * (k 5*y 4*(3*D)) by
          linarith only [he,mul_le_mul_of_nonneg_left (add_le_add hY hW)
            (mul_pos (hk 7) hb).le]) (hk 7)) hH.le]
  apply le_of_mul_le_mul_left _ hH
  have hw : θ * (m+j*b) = w := q.wu
  have hr : b + 2*k 6 ≤ 2*H := by unfold H; linarith only [hb,hm]
  have ht : m+j*b+b*(1-j) ≤ H := by unfold H; linarith only [hk 6]
  linarith only [mul_le_mul_of_nonneg_left hc h₀,hT,mul_le_mul_of_nonneg_left hC q.ht,
    congrArg (fun t => t*(3*D)) hw,mul_le_mul_of_nonneg_right hr (mul_nonneg h₀ hD),
    mul_le_mul_of_nonneg_right ht (mul_nonneg q.ht hD)]

/-- The three inputs to the balanced drift all read the same output
up to a common, rate-independent sensor error and the complex cost. -/
theorem BalanceRow.three_readings (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hp : ∀ x ∈ S, x 3 ≤ E) {V : ℝ} (hv : ∀ x ∈ S, |x 4 - y 4| ≤ V)
    (hW : E * V / y 4 ≤ D) (hX : M 0 ≤ D) (hY : M 3 ≤ 2 * D)
    (hH : M 6 ≤ 0.5 * D) {x : State} (hx : x ∈ S) :
    let F := balancedRow n γ θ j l β s δ x - balancedRow n γ θ j l β s δ y -
      (1-s) * (mixed n γ θ j l x - mixed n γ θ j l y)
    |F + (x 4 - y 4)| ≤ 3 * D + δ * M 6 ∧
    |F - (x 6 - y 6)| ≤ 3.25 * D + δ * M 6 ∧
    |F - (x 3 + x 5 + x 6 + x 7 - (y 3 + y 5 + y 6 + y 7))| ≤ 3 * D + δ * M 6 := by
  intro F
  have hD := (h 0).pos.trans hX
  have h₀ := sub_nonneg.mpr q.t1
  have ht := q.atp_quarter hk hm hy hS h hX hY
  have hj := q.donor_quarter hk hm hy hS h hp hv hW hY
  have hfree := q.free_contrast hk hm hy hS h hp hv hW hX hY hx
  have hxR : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  have hyR : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have aux {a : ℝ} (ha : 0 ≤ a) (i : Filters.Index) :
      -(a * M i) ≤ a * obs y i x ∧ a * obs y i x ≤ a * M i := by
    rw [← abs_le,abs_mul,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left ((h i).bound x hx) ha
  have h₁ := aux q.ht 3
  have h₂ := aux h₀ 3
  have h₃ := aux (mul_nonneg q.ht q.hj) 5
  have h₄ := aux (mul_nonneg q.ht (sub_nonneg.mpr q.j1)) 5
  have h₅ := aux q.hl 2
  have h₆ := aux q.hd 6
  have h₇ := abs_le.mp ((h 6).bound x hx)
  norm_num [F,balancedRow,residual,obs,Filters.read] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ ⊢
  refine ⟨abs_le.mpr ?_,abs_le.mpr ?_,abs_le.mpr ?_⟩
  · constructor <;> linarith only [hxR,hyR,hfree,h₄.1,h₄.2,h₅.1,h₅.2,h₆.1,h₆.2,
      mul_le_mul_of_nonneg_left (le_abs_self (x 3-y 3)) h₀,
      mul_le_mul_of_nonneg_left (neg_le_abs (x 3-y 3)) h₀,ht,
      mul_nonneg (mul_nonneg q.ht q.hj) (h 5).pos,mul_nonneg h₀ hD]
  · constructor <;> linarith only [h₂.1,h₂.2,h₃.1,h₃.2,h₅.1,h₅.2,h₆.1,h₆.2,h₇.1,h₇.2,
      ht,hH,mul_le_mul_of_nonneg_left hj q.ht,mul_le_mul_of_nonneg_left hY h₀,
      mul_nonneg q.ht hD]
  constructor <;> linarith only [h₁.1,h₁.2,h₃.1,h₃.2,h₅.1,h₅.2,h₆.1,h₆.2,ht,
    mul_le_mul_of_nonneg_left hj q.ht,mul_le_mul_of_nonneg_left hY q.ht,
    mul_nonneg h₀ hD,hD]

/-- At stationarity the three readings enclose zero. -/
theorem BalanceRow.contrast_stationary (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hp : ∀ x ∈ S, x 3 ≤ E) {V : ℝ} (hv : ∀ x ∈ S, |x 4 - y 4| ≤ V)
    (hW : E * V / y 4 ≤ D) (hX : M 0 ≤ D) (hY : M 3 ≤ 2 * D)
    (hH : M 6 ≤ 0.5 * D)
    {u : State} (hu : u ∈ S)
    (hs : balancedRow n γ θ j l β s δ (velocity k m E R u) = 0) :
    |balancedRow n γ θ j l β s δ u - balancedRow n γ θ j l β s δ y -
      (1-s)*(mixed n γ θ j l u - mixed n γ θ j l y)| ≤ 3.25 * D + δ * M 6 := by
  let L := balancedRow n γ θ j l β s δ
  let Z := mixed n γ θ j l
  let F := fun v => L v - L y - (1-s)*(Z v - Z y)
  have hD := (h 0).pos.trans hX
  obtain ⟨h₁,h₂,h₃⟩ := q.three_readings hk hm hy hS h hp hv hW hX hY hH hu
  change |F u + (u 4 - y 4)| ≤ _ at h₁
  change |F u - (u 6 - y 6)| ≤ _ at h₂
  change |F u - _| ≤ _ at h₃
  have hi := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg q.hs q.ht) q.hj) (hk 5).le)
    (hS.nonneg u hu 3)
  have hj := mul_nonneg (mul_nonneg q.hd (hk 8).le) (hS.nonneg u hu 0)
  have hFu : |F u| ≤ 3.25 * D + δ * M 6 := by
    rw [q.drift R u (congrFun (hS.totals u hu) 0)] at hs
    rw [abs_le]
    constructor <;> by_contra! he
    · linarith only [hs,
        mul_nonneg hi (show 0 ≤ u 4-y 4 by linarith only [he,(abs_le.mp h₁).1,hD]),
        mul_nonpos_of_nonneg_of_nonpos hj
          (show u 6-y 6 ≤ 0 by linarith only [he,(abs_le.mp h₂).1]),
        mul_neg_of_pos_of_neg hm (show u 3+u 5+u 6+u 7-(y 3+y 5+y 6+y 7) < 0 by
          linarith only [he,(abs_le.mp h₃).1,hD])]
    linarith only [hs,
      mul_nonpos_of_nonneg_of_nonpos hi
        (show u 4-y 4 ≤ 0 by linarith only [he,(abs_le.mp h₁).2,hD]),
      mul_nonneg hj (show 0 ≤ u 6-y 6 by linarith only [he,(abs_le.mp h₂).2]),
      mul_pos hm (show 0 < u 3+u 5+u 6+u 7-(y 3+y 5+y 6+y 7) by
        linarith only [he,(abs_le.mp h₃).2,hD])]
  exact hFu

/-- At an absolute mixed peak, the free regulator loss is bounded
by the two errors in reading the balanced drift. -/
theorem BalanceRow.contrast_feedback (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hp : ∀ x ∈ S, x 3 ≤ E) {V : ℝ} (hv : ∀ x ∈ S, |x 4 - y 4| ≤ V)
    (hW : E * V / y 4 ≤ D) (hX : M 0 ≤ D) (hY : M 3 ≤ 2 * D)
    (hH : M 6 ≤ 0.5 * D)
    {x : State} (hx : x ∈ S) {a : ℝ} (ha : |a| = 1)
    (hmax : ∀ u ∈ S, |mixed n γ θ j l u - mixed n γ θ j l y| ≤
      a * (mixed n γ θ j l x - mixed n γ θ j l y)) :
    a * (y 4 - x 4) ≤ 6.25 * D + 2 * δ * M 6 := by
  let L := balancedRow n γ θ j l β s δ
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
  let Z := mixed n γ θ j l
  let F := fun v => L v - L y - (1-s)*(Z v - Z y)
  have hFu : |F u| ≤ 3.25 * D + δ * M 6 :=
    q.contrast_stationary hk hm hy hS h hp hv hW hX hY hH hu hs
  have hFx : |F x + (x 4 - y 4)| ≤ 3 * D + δ * M 6 :=
    (q.three_readings hk hm hy hS h hp hv hW hX hY hH hx).1
  have hm' : |Z u - Z y| ≤ a * (Z x - Z y) := hmax u hu
  have hr := abs_add_le (F u) ((1-s)*(Z u-Z y))
  unfold F at hr
  rw [sub_add_cancel,abs_mul,abs_of_nonneg (sub_nonneg.mpr q.s1)] at hr
  have aux (v : ℝ) : a*v ≤ |v| := by
    simpa only [abs_mul,ha,one_mul] using le_abs_self (a*v)
  have hy' := aux (-(F x + (x 4-y 4)))
  rw [abs_neg] at hy'
  unfold F at *
  linarith only [hy',hFx,aux (L x-L y),hu',hr,hFu,
    mul_le_mul_of_nonneg_left hm' (sub_nonneg.mpr q.s1)]

/-- Conservation gives the two input bounds needed for the contrast estimate. -/
theorem contrast_data (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i)) :
    (∀ x ∈ S, x 3 ≤ E) ∧ (∀ x ∈ S, |x 4 - y 4| ≤ M 4 + M 5) := by
  constructor
  · intro x hx
    have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals x hx) 0
    have hn := hS.nonneg x hx
    linarith only [he,hn 0,hn 1,hn 2,hn 5,hn 7]
  intro x hx
  have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  have hy' : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have he : x 4 - y 4 = -(obs y 4 x + obs y 5 x) := by
    norm_num [obs,Filters.read]
    linarith only [ht,hy']
  rw [he,abs_neg]
  exact (abs_add_le _ _).trans (add_le_add ((h 4).bound x hx) ((h 5).bound x hx))

/-- Apply the local donor bound with the three readings. -/
theorem BalanceRow.contrast_mixed (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hW : E * (M 4 + M 5) / y 4 ≤ D) (hX : M 0 ≤ D) (hY : M 3 ≤ 2 * D)
    (hH : M 6 ≤ 0.37 * D)
    {P : ℝ} (hG : ∀ v ∈ S, 0 < obs y 0 v → v 3 ≤ P)
    (hp : ∀ v ∈ S, mixed n γ θ j l (velocity k m E R v) = 0 →
      (∀ z ∈ S, mixed n γ θ j l z ≤ mixed n γ θ j l v) → obs y 0 v < 0 → v 3 ≤ P)
    {x : State} (hx : x ∈ S) (hP : 0 ≤ P) :
    let K := θ * (M 3 + j * M 5) + (γ-l) * M 2
    y 4 * (w + n * (k 0 + m)) *
      (|mixed n γ θ j l x - mixed n γ θ j l y| - K) ≤
      n * (y 4 * n * k 0 * M 6 + w * P * (6.25 * D + 2 * δ * M 6)) := by
  obtain ⟨he,hv⟩ := contrast_data hm hy hS h
  have hD := (h 0).pos.trans hX
  apply q.mixed_feedback hk hm hy hS h _ _ hP hG hp hx
  · have := q.hd
    have := (h 6).pos
    positivity
  intro v hv' a ha
  exact q.contrast_feedback hk hm hy hS h he hv hW hX hY
    (by linarith only [hH,hD]) hv' ha

/-- The free regulator forcing in the stimulated band. -/
theorem BalanceRow.contrast_input (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R) (ho : 15 * m ≤ k 10)
    (hD : 0 ≤ D) (hH : M 6 ≤ 0.37 * D) :
    E * (6.25 * D + 2 * δ * M 6) ≤ 0.322 * y 4 * D := by
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hc : 6.25 * E + 0.74 * δ * E ≤ 0.322 * y 4 := by
    linarith only [q.weight_cap hk hm hE hy hr hp ho,he,ht,hp,hr,hE,
      hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]
  linarith only [mul_le_mul_of_nonneg_right hc hD,
    mul_le_mul_of_nonneg_left hH (mul_nonneg hE.le q.hd)]

/-- The stock displacement with the complex cost set aside. -/
theorem BalanceRow.contrast_stock_gap (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R) (ho : 15 * m ≤ k 10)
    (hh : y 7 ≤ 0.0625 * y 0)
    (hX : M 0 ≤ D) (hY : M 3 ≤ 2 * D)
    (hH : M 6 ≤ 0.37 * D) (hj : j * M 5 ≤ 0.75 * D)
    (hW : E * (M 4 + M 5) / y 4 ≤ D)
    (hT : M 2 ≤ 3 * D) :
    n * E * (M 0 - M 6) ≤ (0.343 * n * y 0 + 11.5 * E) * D := by
  have hD := (h 0).pos.trans hX
  have hn := q.hn₀
  have hP (v) (hv : v ∈ S) : v 3 ≤ E := by
    have he : v 0 + v 1 + v 2 + v 3 + v 5 + v 7 = E := congrFun (hS.totals v hv) 0
    have hu := hS.nonneg v hv
    linarith only [he,hu 0,hu 1,hu 2,hu 5,hu 7]
  obtain ⟨x,hx,hx'⟩ := (h 0).attained
  have hi := q.contrast_mixed hk hm hy hS h hW hX hY hH
    (P := E) (fun _ hv _ => hP _ hv) (fun _ hv _ _ _ => hP _ hv) hx hE.le
  dsimp only at hi
  have hb := q.contrast_input hk hm hE hy hr hp ho hD hH
  let K := θ * (M 3 + j * M 5) + (γ-l) * M 2
  have hK : K ≤ 5.75 * D := by
    unfold K
    linarith only [hT,mul_le_mul_of_nonneg_left hY q.ht,mul_le_mul_of_nonneg_left hj q.ht,
      mul_le_mul_of_nonneg_right q.t1 hD,mul_le_mul_of_nonneg_right q.g1 (h 2).pos,
      mul_nonneg q.hl (h 2).pos]
  have ht := abs_sub (mixed n γ θ j l x - mixed n γ θ j l y + n * obs y 0 x)
    (mixed n γ θ j l x - mixed n γ θ j l y)
  rw [add_sub_cancel_left,abs_mul,abs_of_pos hn,hx'] at ht
  let L := w + n * (k 0 + m)
  have hL : 0 < L := add_pos q.hw (mul_pos hn (add_pos (hk 0) hm))
  have hmixed : L * (n * (M 0 - M 6) - 11.5 * D) ≤ 0.322 * n * w * D := by
    apply le_of_mul_le_mul_left _ (hy.1 4)
    have hz : n * M 0 - 11.5 * D ≤ |mixed n γ θ j l x - mixed n γ θ j l y| - K := by
      unfold K at *
      linarith only [hK,ht,(q.split_cost h hx).1]
    have ha := mul_le_mul_of_nonneg_left hz (mul_pos (hy.1 4) hL).le
    unfold K L at *
    linarith only [hi,ha,mul_le_mul_of_nonneg_left hb (mul_pos hn q.hw).le,
      mul_nonneg (mul_pos (mul_pos (hy.1 4) hn) (add_pos q.hw (mul_pos hn hm))).le (h 6).pos]
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hw : w * E ≤ L * (y 0 + y 7) := by
    have h₀ := q.stock (E := E) (R := R) y
    rw [show velocity k m E R y = 0 from funext hy.2,
      show mixed n γ θ j l 0 = 0 by simp [mixed]] at h₀
    unfold L
    linarith only [h₀,congrArg (fun t => w*t) he,mul_pos (mul_pos hn (hk 0)) (hy.1 7)]
  have hZ : n * E * (M 0 - M 6) ≤ (0.343 * n * y 0 + 11.5 * E) * D := by
    apply le_of_mul_le_mul_left _ hL
    linarith only [mul_le_mul_of_nonneg_left hmixed hE.le,
      mul_le_mul_of_nonneg_right hw (mul_nonneg hn.le hD),
      mul_le_mul_of_nonneg_left hh (mul_nonneg (mul_pos hn hL).le hD),
      mul_nonneg (mul_pos (mul_pos hn hL) (hy.1 0)).le hD]
  exact hZ

end LeanTheory.CRN.Design.Critical.Driven
