/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenFastCompetition

/-! # Regulator feedback at a signed sensor peak -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}
variable {s δ D : ℝ}

/-- Corrections for the mixed and output rows with their actual weights. -/
theorem BalanceRow.split_cost (q : BalanceRow k m E y n γ θ j l w β s δ)
    (h : ∀ i, Peak S (obs y i) (M i)) {x : State} (hx : x ∈ S) :
    |mixed n γ θ j l x - mixed n γ θ j l y + n * obs y 0 x| ≤
      θ * (M 3 + j * M 5) + (γ-l) * M 2 ∧
    |balancedRow n γ θ j l β s δ x - balancedRow n γ θ j l β s δ y -
      (1-s) * (mixed n γ θ j l x - mixed n γ θ j l y) - obs y 4 x| ≤
      (1-θ) * M 3 + θ * j * M 5 + l * M 2 + δ * M 6 := by
  have aux {a : ℝ} (ha : 0 ≤ a) (i : Filters.Index) :
      -(a * M i) ≤ a * obs y i x ∧ a * obs y i x ≤ a * M i := by
    rw [← abs_le,abs_mul,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left ((h i).bound x hx) ha
  have h₁ := aux q.ht 3
  have h₂ := aux (sub_nonneg.mpr q.t1) 3
  have h₃ := aux (mul_nonneg q.ht q.hj) 5
  have h₄ := aux (sub_nonneg.mpr q.lg) 2
  have h₅ := aux q.hl 2
  have h₆ := aux q.hd 6
  norm_num [obs,Filters.read,balancedRow,mixed,residual] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,h₅.1,h₅.2,h₆.1,h₆.2]

/-- At an absolute mixed peak, only the adverse direction of the free
regulator deviation needs control. No peak of the output appears. -/
theorem BalanceRow.signed_regulator (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hY : M 3 ≤ D) (hC : M 5 ≤ D) (hH : M 6 ≤ D)
    {x : State} (hx : x ∈ S) {a : ℝ} (ha : |a| = 1)
    (hmax : ∀ u ∈ S, |mixed n γ θ j l u - mixed n γ θ j l y| ≤
      a * (mixed n γ θ j l x - mixed n γ θ j l y)) :
    a * (y 4 - x 4) ≤ D + M 5 +
      2 * ((1-θ) * M 3 + θ * j * M 5 + l * M 2 + δ * M 6) := by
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
  have hv := q.stationary_bound hk hm hy hS h hu hs (D := D/4)
    (by linarith only [hY]) (by linarith only [hC]) (by linarith only [hH])
  let Z := mixed n γ θ j l
  let J := (1-θ) * M 3 + θ * j * M 5 + l * M 2 + δ * M 6
  have corr (v) (hv : v ∈ S) : |L v - L y - (1-s)*(Z v - Z y) - obs y 4 v| ≤ J :=
    (q.split_cost h hv).2
  have h₂ := abs_add_le (L u - L y - (1-s)*(Z u - Z y) - obs y 4 u) (obs y 4 u)
  rw [sub_add_cancel] at h₂
  have h₃ := abs_add_le (L u - L y - (1-s)*(Z u - Z y)) ((1-s)*(Z u - Z y))
  rw [sub_add_cancel,abs_mul (1-s),abs_of_nonneg (sub_nonneg.mpr q.s1)] at h₃
  have aux (v : ℝ) : a*v ≤ |v| := by
    simpa only [abs_mul,ha,one_mul] using le_abs_self (a*v)
  have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  have ht' : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hr : y 4 - x 4 = obs y 4 x + obs y 5 x := by
    norm_num [obs,Filters.read]
    linarith only [ht,ht']
  rw [hr]
  have hm' : |Z u - Z y| ≤ a * (Z x - Z y) := hmax u hu
  have ax := aux (-(L x - L y - (1-s)*(Z x - Z y) - obs y 4 x))
  rw [abs_neg] at ax
  unfold J at *
  linarith only [ax,corr x hx,corr u hu,h₂,h₃,hv,hu',aux (L x - L y),
    aux (obs y 5 x),(h 5).bound x hx,mul_le_mul_of_nonneg_left hm' (sub_nonneg.mpr q.s1)]

/-- A bound on the mixed displacement driven only by sensor deviations.
The large coefficient of the ADP stock also enters the damping. -/
theorem BalanceRow.mixed_feedback (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    {W : ℝ} (hd' : 0 ≤ W)
    (feedback : ∀ x ∈ S, ∀ a : ℝ, |a| = 1 →
      (∀ v ∈ S, |mixed n γ θ j l v - mixed n γ θ j l y| ≤
        a * (mixed n γ θ j l x - mixed n γ θ j l y)) → a * (y 4 - x 4) ≤ W)
    {P : ℝ} (hP : 0 ≤ P) (hG : ∀ v ∈ S, 0 < obs y 0 v → v 3 ≤ P)
    (hp : ∀ v ∈ S, mixed n γ θ j l (velocity k m E R v) = 0 →
      (∀ z ∈ S, mixed n γ θ j l z ≤ mixed n γ θ j l v) → obs y 0 v < 0 → v 3 ≤ P)
    {x : State} (hx : x ∈ S) :
    let K := θ * (M 3 + j * M 5) + (γ-l) * M 2
    y 4 * (w + n * (k 0 + m)) *
      (|mixed n γ θ j l x - mixed n γ θ j l y| - K) ≤
      n * (y 4 * n * k 0 * M 6 + w * P * W) := by
  intro K
  let Z := mixed n γ θ j l
  obtain ⟨u,hu,hmax⟩ := hS.compact.exists_isMaxOn ⟨x,hx⟩
    (show Continuous (fun v => |Z v - Z y|) by unfold Z mixed; fun_prop).continuousOn
  obtain ⟨g,hg,hc,hd⟩ := hS.lift u hu
  have dh := hd 0
  rw [hg] at dh
  have h' := hasDerivAt_pi.mp dh
  have hs := stationary (u := fun v => Z v - Z y)
    (du := fun v => Z (velocity k m E R v)) hu (fun _ hv => hmax hv) g hg hc
    (((((((h' 3).add (h' 5)).sub ((h' 5).const_mul j)).const_mul θ).add
      ((h' 2).const_mul (γ-l))).sub (((h' 0).add (h' 7)).const_mul n)).sub_const (Z y))
  unfold Z at hs
  have he := q.stock (E := E) (R := R) y
  rw [show velocity k m E R y = 0 from funext hy.2,show mixed n γ θ j l 0 = 0 by
    simp [mixed]] at he
  have hs₀ := hs
  rw [q.stock] at hs
  have h₀ : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have h₁ : u 0 + u 1 + u 2 + u 3 + u 5 + u 7 = E := congrFun (hS.totals u hu) 0
  have hid : (w + n * (k 0 + m)) * obs y 0 u =
      n * k 0 * obs y 6 u + θ * j * k 5 * u 3 * (u 4 - y 4) := by
    norm_num [obs,Filters.read]
    linarith only [hs,he,congrArg (fun t => w * t) h₀,congrArg (fun t => w * t) h₁]
  obtain ⟨a,ha,ha'⟩ : ∃ a : ℝ, |a| = 1 ∧ a * (Z u - Z y) = |Z u - Z y| := by
    rcases le_total 0 (Z u - Z y) with h'|h'
    · exact ⟨1,abs_one,by rw [one_mul,abs_of_nonneg h']⟩
    exact ⟨-1,by norm_num,by rw [neg_one_mul,abs_of_nonpos h']⟩
  have hv : a * (y 4 - u 4) ≤ W :=
    feedback u hu a ha (fun v hv => (hmax hv).trans_eq ha'.symm)
  have hq : θ * j * k 5 * y 4 ≤ w := by linarith only [q.wu,mul_nonneg q.ht hm.le]
  have hn := hS.nonneg u hu 3
  have ht := mul_nonneg (mul_nonneg q.ht q.hj) (hk 5).le
  have h₆ : -(a * obs y 6 u) ≤ M 6 := by
    apply (neg_le_abs _).trans
    rw [abs_mul,ha,one_mul]
    exact (h 6).bound u hu
  have hL := mul_pos (hy.1 4) (add_pos q.hw (mul_pos q.hn₀ (add_pos (hk 0) hm)))
  have hi : y 4 * (w + n * (k 0 + m)) * (-(a * obs y 0 u)) ≤
      y 4 * n * k 0 * M 6 + w * P * W := by
    by_cases ht₀ : 0 ≤ a * obs y 0 u
    · exact (mul_nonpos_of_nonneg_of_nonpos hL.le (neg_nonpos.mpr ht₀)).trans
        (add_nonneg (mul_nonneg (mul_pos (mul_pos (hy.1 4) q.hn₀) (hk 0)).le (h 6).pos)
          (mul_nonneg (mul_nonneg q.hw.le hP) hd'))
    have huP : u 3 ≤ P := by
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp ha with hp₁|hp₁
      · rw [hp₁,one_mul] at ht₀ ha'
        apply hp u hu hs₀ _ (lt_of_not_ge ht₀)
        intro z hz
        change Z z ≤ Z u
        linarith only [ha',le_abs_self (Z z - Z y),show |Z z - Z y| ≤ |Z u - Z y| from hmax hz]
      rw [hp₁,neg_one_mul] at ht₀
      have ho : 0 < obs y 0 u := by linarith only [ht₀]
      exact hG u hu ho
    have hp' := mul_le_mul hq huP hn q.hw.le
    linarith only [congrArg (fun t => a * y 4 * t) hid,
      mul_le_mul_of_nonneg_right hp' hd',
      mul_le_mul_of_nonneg_left hv (mul_nonneg (mul_nonneg ht (hy.1 4).le) hn),
      mul_le_mul_of_nonneg_left h₆ (mul_pos (mul_pos (hy.1 4) q.hn₀) (hk 0)).le]
  have hc' : a * (Z u - Z y + n * obs y 0 u) ≤ K := by
    apply (le_abs_self _).trans
    rw [abs_mul,ha,one_mul]
    exact (q.split_cost h hu).1
  have hb : |Z x - Z y| - K ≤ n * (-(a * obs y 0 u)) := by
    linarith only [hc',ha',show |Z x - Z y| ≤ |Z u - Z y| from hmax hx]
  change y 4 * (w + n * (k 0 + m)) * (|Z x - Z y| - K) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hb hL.le,mul_le_mul_of_nonneg_left hi q.hn₀.le]

/-- A bound on the mixed displacement driven only by sensor deviations.
The large coefficient of the ADP stock also enters the damping. -/
theorem BalanceRow.signed_mixed_local (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hY : M 3 ≤ D) (hC : M 5 ≤ D) (hH : M 6 ≤ D)
    {P : ℝ} (hP : 0 ≤ P) (hG : ∀ v ∈ S, 0 < obs y 0 v → v 3 ≤ P)
    (hp : ∀ v ∈ S, mixed n γ θ j l (velocity k m E R v) = 0 →
      (∀ z ∈ S, mixed n γ θ j l z ≤ mixed n γ θ j l v) → obs y 0 v < 0 → v 3 ≤ P)
    {x : State} (hx : x ∈ S) :
    let K := θ * (M 3 + j * M 5) + (γ-l) * M 2
    let J := (1-θ) * M 3 + θ * j * M 5 + l * M 2 + δ * M 6
    y 4 * (w + n * (k 0 + m)) *
      (|mixed n γ θ j l x - mixed n γ θ j l y| - K) ≤
      n * (y 4 * n * k 0 * M 6 + w * P * (D + M 5 + 2 * J)) := by
  intro K J
  have hj : 0 ≤ J := by
    unfold J
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr q.t1) (h 3).pos)
      (mul_nonneg (mul_nonneg q.ht q.hj) (h 5).pos)) (mul_nonneg q.hl (h 2).pos))
      (mul_nonneg q.hd (h 6).pos)
  have hd' := add_nonneg (add_nonneg ((h 3).pos.trans hY) (h 5).pos) (mul_nonneg
    (by norm_num : (0:ℝ) ≤ 2) hj)
  exact q.mixed_feedback hk hm hy hS h hd'
    (fun _ hu _ ha => q.signed_regulator hk hm hy hS h hY hC hH hu ha) hP hG hp hx

/-- A bound on the mixed displacement driven only by sensor deviations.
The large coefficient of the ADP stock also enters the damping. -/
theorem BalanceRow.signed_mixed (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hY : M 3 ≤ D) (hC : M 5 ≤ D) (hH : M 6 ≤ D)
    {P : ℝ} (hp : ∀ v ∈ S, v 3 ≤ P)
    {x : State} (hx : x ∈ S) :
    let K := θ * (M 3 + j * M 5) + (γ-l) * M 2
    let J := (1-θ) * M 3 + θ * j * M 5 + l * M 2 + δ * M 6
    y 4 * (w + n * (k 0 + m)) *
      (|mixed n γ θ j l x - mixed n γ θ j l y| - K) ≤
      n * (y 4 * n * k 0 * M 6 + w * P * (D + M 5 + 2 * J)) := by
  exact q.signed_mixed_local hk hm hy hS h hY hC hH ((hS.nonneg x hx 3).trans (hp x hx))
    (fun v hv _ => hp v hv)
    (fun v hv _ _ _ => hp v hv) hx

/-- ATP tracking also gains a factor of four once its actual weight
in the residual is included. -/
theorem BalanceRow.atp_quarter (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hX : M 0 ≤ D) (hY : M 3 ≤ 2 * D) :
    l * M 2 ≤ (1-θ) * (0.75 * D) := by
  have h₂ := hy.2 2
  norm_num [envz_field] at h₂
  have h₀ := add_pos (hy.1 1) (hy.1 2)
  have hi : l * y 2 ≤ (1-θ) * (y 1 + y 2) / 4 := by
    apply le_of_mul_le_mul_left _ (mul_pos (hk 2) h₀)
    have he : (k 2 + (k 3 + k 4 + m)) * y 2 = k 2 * (y 1 + y 2) := by
      linarith only [h₂]
    have ht : l * (k 2 + (k 3 + k 4 + m)) = (1-θ) * k 4 := by
      linarith only [q.wc,q.wt]
    linarith only [congrArg (fun t => l * y 2 * t) he,congrArg (fun t => y 2 ^ 2 * t) ht,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr q.t1) (hk 2).le) (sq_nonneg (y 1-y 2)),
      congrArg (fun t => (1-θ) * y 2 * t) h₂,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr q.t1) (add_pos (hk 3) hm).le) (sq_nonneg (y 2))]
  have hj : l * (y 2 / (y 1 + y 2)) ≤ (1-θ)/4 := by
    rw [← mul_div_assoc,div_le_iff₀ h₀]
    linarith only [hi]
  have hv := mul_le_mul_of_nonneg_left (nucleotide_atp hk hm hy hS h) q.hl
  linarith only [hv,mul_le_mul_of_nonneg_right hj (add_nonneg (h 0).pos (h 3).pos),
    mul_le_mul_of_nonneg_left hX (sub_nonneg.mpr q.t1),
    mul_le_mul_of_nonneg_left hY (sub_nonneg.mpr q.t1)]

/-- In the stimulated band the adverse regulator contribution at a
mixed peak costs at most 55 percent of the common input radius. -/
theorem BalanceRow.signed_band (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R) (ho : 15 * m ≤ k 10)
    (hX : M 0 ≤ D) (hY : M 3 ≤ 2 * D) (hC : M 5 ≤ 3 * D)
    (hH : M 6 ≤ 0.4 * D) (hj : j * M 5 ≤ 0.75 * D) :
    E * (3 * D + M 5 + 2 * ((1-θ)*M 3 + θ*j*M 5 + l*M 2 + δ*M 6)) ≤
      0.55 * y 4 * D := by
  have hD := (h 0).pos.trans hX
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hi : (1-θ)*M 3 + θ*j*M 5 + l*M 2 ≤ 2.75 * D := by
    linarith only [q.atp_quarter hk hm hy hS h hX hY,
      mul_le_mul_of_nonneg_left hY (sub_nonneg.mpr q.t1),
      mul_le_mul_of_nonneg_left hj q.ht,mul_nonneg q.ht hD]
  have hc : 11.5 * E + 0.8 * δ * E ≤ 0.55 * y 4 := by
    linarith only [q.weight_cap hk hm hE hy hr hp ho,he,ht,hp,hr,hE,
      hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]
  linarith only [mul_le_mul_of_nonneg_right hc hD,
    mul_le_mul_of_nonneg_left hi hE.le,mul_le_mul_of_nonneg_left hC hE.le,
    mul_le_mul_of_nonneg_left hH (mul_nonneg hE.le q.hd)]

/-- Separate the removal-complex cost before using its occupancy bound. -/
theorem BalanceRow.stock_gap (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R) (ho : 15 * m ≤ k 10)
    (hh : y 7 ≤ 0.0625 * y 0)
    (hX : M 0 ≤ D) (hY : M 3 ≤ 2 * D) (hC : M 5 ≤ 3 * D)
    (hH : M 6 ≤ 0.4 * D) (hj : j * M 5 ≤ 0.75 * D)
    (hT : M 2 ≤ 3 * D) :
    n * E * (M 0 - M 6) ≤ (0.585 * n * y 0 + 11.5 * E) * D := by
  have hD := (h 0).pos.trans hX
  have hn := q.hn₀
  have hP (v) (hv : v ∈ S) : v 3 ≤ E := by
    have he : v 0 + v 1 + v 2 + v 3 + v 5 + v 7 = E := congrFun (hS.totals v hv) 0
    have hu := hS.nonneg v hv
    linarith only [he,hu 0,hu 1,hu 2,hu 5,hu 7]
  obtain ⟨x,hx,hx'⟩ := (h 0).attained
  have hi := q.signed_mixed hk hm hy hS h
    (show M 3 ≤ 3 * D by linarith only [hY,hD]) hC
    (by linarith only [hH,hD]) hP hx
  dsimp only at hi
  have hb := q.signed_band hk hm hE hy hS h hr hp ho hX hY hC hH hj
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
  have hmixed : L * (n * (M 0 - M 6) - 11.5 * D) ≤ 0.55 * n * w * D := by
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
  have hZ : n * E * (M 0 - M 6) ≤ (0.585 * n * y 0 + 11.5 * E) * D := by
    apply le_of_mul_le_mul_left _ hL
    linarith only [mul_le_mul_of_nonneg_left hmixed hE.le,
      mul_le_mul_of_nonneg_right hw (mul_nonneg hn.le hD),
      mul_le_mul_of_nonneg_left hh (mul_nonneg (mul_pos hn hL).le hD),
      mul_nonneg (mul_pos (mul_pos hn hL) (hy.1 0)).le hD]
  exact hZ

/-- The stock deviation scales with the equilibrium free ADP fraction,
up to an explicit inverse competition correction. -/
theorem BalanceRow.relative_stock (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R) (ho : 15 * m ≤ k 10)
    (hl : 0.24 * R ≤ y 6 + y 7) (hh : y 7 ≤ 0.0625 * y 0)
    (hX : M 0 ≤ D) (hY : M 3 ≤ 2 * D) (hC : M 5 ≤ 3 * D)
    (hH : M 6 ≤ 0.4 * D) (hj : j * M 5 ≤ 0.75 * D)
    (hT : M 2 ≤ 3 * D) (hV : E * M 4 ≤ y 4 * D) :
    n * E * M 0 ≤ (0.95 * n * y 0 + 14.55 * E) * D := by
  have hD := (h 0).pos.trans hX
  have hn := q.hn₀
  have hZ := q.stock_gap hk hm hE hy hS h hr hp ho hh hX hY hC hH hj hT
  have ht' : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hv : n * E * y 0 * M 4 ≤ R * (0.76 * n * y 0 * D) := by
    linarith only [mul_le_mul_of_nonneg_left hV (mul_pos hn (hy.1 0)).le,
      mul_le_mul_of_nonneg_right (show y 4 ≤ 0.76 * R by linarith only [ht',hl,hy.1 5])
        (mul_nonneg (mul_pos hn (hy.1 0)).le hD)]
  have ha := hy.1 0
  have hu := turnover_removal hk hm hy hS h hr hl hh (mul_pos hn hE)
    (by positivity) hZ hv (by positivity)
  linarith only [hu,hZ,mul_nonneg (mul_pos hn ha).le hD,mul_nonneg hE.le hD]

/-- The relative ADP estimate on an arbitrary compact complete core
requires no comparison of production, transfer or release rates. -/
theorem stock_fraction (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    {U : Filters.Index → ℝ} (hu : ∀ i, Peak S (obs y i) (U i))
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R) (hh : y 7 ≤ 0.0625 * y 0)
    (ho : 15 * m ≤ k 10) :
    let D := max (U 0) (E * (U 4 + U 5) / y 4)
    loadRatio k m * E * U 0 ≤ (0.95 * loadRatio k m * y 0 + 14.55 * E) * D := by
  intro D
  obtain ⟨γ,θ,j,l,w,β,s,δ,q⟩ := balanced_exists hk hm hy
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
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
  have hD := (hu 0).pos.trans hX
  have hV : E * U 4 ≤ y 4 * D := by
    linarith only [(div_le_iff₀ (hy.1 4)).mp hW,mul_nonneg hE.le (hu 5).pos]
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hH : U 6 ≤ 0.4 * D := by
    by_contra! hh'
    have hv' : 1 * y 0 * U 4 ≤ R * (0.76 * D) := by
      have he' : y 0 ≤ E := by linarith only [he,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
      linarith only [hV,mul_le_mul_of_nonneg_right he' (hu 4).pos,
        mul_le_mul_of_nonneg_right (show y 4 ≤ 0.76 * R by linarith only [ht,hp,hy.1 5]) hD]
    have hi := turnover_removal hk hm hy hS hu hr hp hh zero_lt_one
      (by positivity : 0 ≤ 0.6 * D) (by linarith only [hX,hh']) hv' (by positivity)
    linarith only [hi,hh',hD]
  exact q.relative_stock hk hm hE hy hS hu hr hp' ho hp hh hX hY hC hH
    (q.donor_quarter hk hm hy hS hu h₃ hv₀ hW hY) hT hV

/-- At high competition, a regulator deviation is necessary to sustain
any ADP stock deviation, with an explicit occupancy dependent gain. -/
theorem stock_from_regulator (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    {U : Filters.Index → ℝ} (hu : ∀ i, Peak S (obs y i) (U i))
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R) (hh : y 7 ≤ 0.0625 * y 0)
    (ho : 15 * m ≤ k 10) (hn : 291 ≤ loadRatio k m) :
    loadRatio k m * y 4 * U 0 ≤
      (0.95 * loadRatio k m * y 0 + 14.55 * E) * (U 4 + U 5) := by
  have hi := stock_fraction hk hm hE hy hS hu hr hp hp' hh ho
  dsimp only at hi
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hn₀ := (load_eq hk hm hy).1
  have ha : 0.95 * loadRatio k m * y 0 + 14.55 * E < loadRatio k m * E := by
    linarith only [mul_le_mul_of_nonneg_right hn hE.le,
      mul_lt_mul_of_pos_left (show y 0 < E by
        linarith only [he,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]) hn₀]
  have hx : U 0 ≤ E * (U 4 + U 5) / y 4 := by
    by_contra! hu'
    rw [max_eq_left hu'.le] at hi
    have hv := div_nonneg (mul_nonneg hE.le (add_nonneg (hu 4).pos (hu 5).pos)) (hy.1 4).le
    exact (mul_lt_mul_of_pos_right ha (hv.trans_lt hu')).not_ge hi
  rw [max_eq_right hx,← mul_div_assoc,le_div_iff₀ (hy.1 4)] at hi
  apply le_of_mul_le_mul_left _ hE
  linarith only [hi]

end LeanTheory.CRN.Design.Critical.Driven
