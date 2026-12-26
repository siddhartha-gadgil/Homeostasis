/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenSignedPeak

/-! # Global convergence with scarce ADP-bound sensor -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}
variable {s δ D : ℝ}

/-- At a large residual peak the free output and removal flux both
move in the direction of the output displacement. -/
theorem BalanceRow.shared_output {σ : ℝ} (q : BalanceRow k m E y n γ θ j l w β σ δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hr₀ : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    {c : ℝ} (hc : c ≤ 1) (hG : M 0 ≤ c * outside y * B)
    (ha : M 0 + M 6 ≤ (1.02 - c) * y 0 * B)
    (hB : 0 < B) (hv : y 4 * B = M 4 + M 5)
    (hX : M 0 ≤ 0.764 * y 0 * B) (hH : M 6 ≤ 0.064 * y 0 * B)
    (hY : M 3 ≤ 2 * (E * B)) (hC : M 5 ≤ 3 * (E * B))
    (hj : j * M 5 ≤ 0.75 * (E * B))
    (hl : ∀ v ∈ S, 0.73 * y 0 ≤ v 0) : False := by
  obtain ⟨x,hx,hx'⟩ := (h 4).attained
  obtain ⟨u,hu,hu',hs⟩ := test_linear hS hx y (residual θ j l β)
      (by unfold residual; fun_prop) (by
    intro g v h
    have h' := hasDerivAt_pi.mp h
    exact (((((h' 6).add (h' 7)).sub ((h' 7).const_mul β)).add
      (((h' 3).add (h' 5)).const_mul (1-θ))).add ((h' 5).const_mul (θ*j))).add
        ((h' 2).const_mul l))
  have heq : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have ha₀ : y 0 ≤ E := by linarith only [heq,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  have hE : 0 < E := (hy.1 0).trans_le ha₀
  have h₀ : M 0 ≤ E * B := by
    linarith only [hX,mul_le_mul_of_nonneg_right ha₀ hB.le,mul_pos (hy.1 0) hB]
  have h₆ : M 6 ≤ 0.064 * (E * B) := by
    linarith only [hH,mul_le_mul_of_nonneg_right ha₀ hB.le,mul_pos (hy.1 0) hB]
  have corr (v) (hv : v ∈ S) :
      |residual θ j l β v - residual θ j l β y - obs y 4 v| ≤ 2.814 * (E * B) := by
    have aux {a : ℝ} (ha : 0 ≤ a) (i : Filters.Index) :
        -(a * M i) ≤ a * obs y i v ∧ a * obs y i v ≤ a * M i := by
      rw [← abs_le,abs_mul,abs_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left ((h i).bound v hv) ha
    have h₂ := aux (sub_nonneg.mpr q.t1) 3
    have h₃ := aux (mul_nonneg q.ht q.hj) 5
    have h₅ := aux q.hl 2
    have h₇ := aux q.hb.le 6
    norm_num [obs,Filters.read,residual] at h₂ h₃ h₅ h₇ ⊢
    rw [abs_le]
    constructor <;> linarith only [h₂.1,h₂.2,h₃.1,h₃.2,h₅.1,h₅.2,h₇.1,h₇.2,
      q.atp_quarter hk hm hy hS h h₀ hY,mul_le_mul_of_nonneg_right q.b1 (h 6).pos,h₆,
      mul_le_mul_of_nonneg_left hY (sub_nonneg.mpr q.t1),
      mul_le_mul_of_nonneg_left hj q.ht,mul_nonneg q.ht (mul_pos hE hB).le]
  have hi : (y 4 - 8.628 * E) * B ≤ |obs y 4 u| := by
    have ax := abs_sub (residual θ j l β x - residual θ j l β y)
      (residual θ j l β x - residual θ j l β y - obs y 4 x)
    rw [sub_sub_cancel,hx'] at ax
    have au := abs_add_le (residual θ j l β u - residual θ j l β y - obs y 4 u) (obs y 4 u)
    rw [sub_add_cancel] at au
    linarith only [ax,au,hu',hv,hC,corr x hx,corr u hu]
  obtain ⟨s,hs₀,hs₁⟩ : ∃ s : ℝ, |s| = 1 ∧ s * obs y 4 u = |obs y 4 u| := by
    rcases le_total 0 (obs y 4 u) with h'|h'
    · exact ⟨1,abs_one,by rw [one_mul,abs_of_nonneg h']⟩
    exact ⟨-1,by norm_num,by rw [neg_one_mul,abs_of_nonpos h']⟩
  rw [← hs₁] at hi
  have low (i : Filters.Index) : -(M i) ≤ s * obs y i u := by
    apply (abs_le.mp _).1
    rw [abs_mul,hs₀,one_mul]
    exact (h i).bound u hu
  have ht : u 4 + u 5 + u 6 + u 7 = R := congrFun (hS.totals u hu) 1
  have ht' : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hr₁ : 0.70 * R - E ≤ y 4 := by
    linarith only [hp,ht',heq,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]
  have hlow : 14.87 * E * B ≤ s * obs y 4 u := by
    linarith only [hi,mul_le_mul_of_nonneg_right hr₁ hB.le,
      mul_le_mul_of_nonneg_right hr₀ hB.le,mul_pos hE hB]
  have hr : s * (u 4 - y 4) ≤ 0 := by
    have he : u 4 - y 4 = -(obs y 4 u + obs y 5 u) := by
      norm_num [obs,Filters.read]
      linarith only [ht,ht']
    rw [he]
    linarith only [hlow,low 5,hC,mul_pos hE hB]
  have hf : c * (productPool y + (y 3 + y 5)) * B <
      s * (obs y 3 u + obs y 4 u) := by
    have hv' := mul_le_mul_of_nonneg_right hc (mul_pos (add_pos (add_pos (hy.1 6) (hy.1 7))
      (add_pos (hy.1 3) (hy.1 5))) hB).le
    unfold productPool
    have he' : y 3 + y 5 ≤ E := by linarith only [heq,hy.1 0,hy.1 1,hy.1 2,hy.1 7]
    linarith only [hv',hi,hY,low 3,mul_le_mul_of_nonneg_right hr₁ hB.le,
      mul_le_mul_of_nonneg_right hr₀ hB.le,mul_le_mul_of_nonneg_right hp hB.le,
      mul_le_mul_of_nonneg_right he' hB.le,mul_pos hE hB]
  have hh : s * obs y 6 u ≤ M 6 := by
    apply le_trans (le_abs_self _)
    rw [abs_mul,hs₀,one_mul]
    exact (h 6).bound u hu
  have ha : -((1.02 - c) * y 0 * B) ≤ s * (u 0 - y 0) := by
    have he' := low 0
    norm_num [obs,Filters.read] at he' hh
    linarith only [he',hh,ha]
  have hy₀ : 1.4 * y 6 * B ≤ s * (u 6 - y 6) := by
    norm_num [obs,Filters.read] at hi hh
    linarith only [hi,hh,h₆,mul_le_mul_of_nonneg_right hr₁ hB.le,
      mul_le_mul_of_nonneg_right hr₀ hB.le,mul_le_mul_of_nonneg_right hp hB.le,
      mul_pos (hy.1 7) hB,mul_pos hE hB]
  have hyx : c * y 0 * y 6 * B ≤ s * (u 0 * u 6 - y 0 * y 6) := by
    linarith only [mul_le_mul_of_nonneg_left hy₀ (hS.nonneg u hu 0),
      mul_le_mul_of_nonneg_left ha (hy.1 6).le,
      mul_le_mul_of_nonneg_right (hl u hu) (mul_pos (hy.1 6) hB).le,
      mul_pos (mul_pos (hy.1 0) (hy.1 6)) hB]
  have he := q.output (E := E) (R := R) y
  rw [show velocity k m E R y = 0 from funext hy.2,show residual θ j l β 0 = 0 by
    simp [residual]] at he
  rw [q.output] at hs
  have h₀ : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have h₁ : u 0 + u 1 + u 2 + u 3 + u 5 + u 7 = E := congrFun (hS.totals u hu) 0
  have hid : m * (obs y 3 u + obs y 4 u) + β * k 8 * (u 0 * u 6 - y 0 * y 6) =
      -(w * obs y 0 u) + θ * j * k 5 * u 3 * (u 4 - y 4) := by
    norm_num [obs,Filters.read]
    linarith only [hs,he,congrArg (fun t => w * t) h₀,congrArg (fun t => w * t) h₁]
  have hf₀ : w * outside y = m * (productPool y + (y 3 + y 5)) + β * k 8 * y 0 * y 6 := by
    unfold outside productPool
    linarith only [he]
  have hθ := mul_nonneg (mul_nonneg (mul_nonneg q.ht q.hj) (hk 5).le) (hS.nonneg u hu 3)
  linarith only [congrArg (fun t => s * t) hid,congrArg (fun t => c * t * B) hf₀,
    mul_lt_mul_of_pos_left hf hm,mul_le_mul_of_nonneg_left hyx (mul_pos q.hb (hk 8)).le,
    mul_le_mul_of_nonneg_left hr hθ,mul_le_mul_of_nonneg_left (low 0) q.hw.le,
    mul_le_mul_of_nonneg_left hG q.hw.le]

/-- At a large residual peak the free output and removal flux both
move in the direction of the output displacement. -/
theorem BalanceRow.scarce_output {σ : ℝ} (q : BalanceRow k m E y n γ θ j l w β σ δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hr₀ : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (ha₀ : 5 * y 0 ≤ E) (hh₀ : y 7 ≤ 0.01 * y 0)
    (hB : 0 < B) (hv : y 4 * B = M 4 + M 5)
    (hX : M 0 ≤ 0.764 * y 0 * B) (hH : M 6 ≤ 0.064 * y 0 * B)
    (hY : M 3 ≤ 2 * (E * B)) (hC : M 5 ≤ 3 * (E * B))
    (hj : j * M 5 ≤ 0.75 * (E * B))
    (hl : ∀ v ∈ S, 0.73 * y 0 ≤ v 0) : False := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  apply q.shared_output hk hm hy hS h hr₀ hp (c := 0.192) (by norm_num) _ _
    hB hv hX hH hY hC hj hl
  · unfold outside
    linarith only [hX,mul_le_mul_of_nonneg_right ha₀ hB.le,
      mul_le_mul_of_nonneg_right hh₀ hB.le,congrArg (fun t => t*B) he,mul_pos (hy.1 0) hB]
  linarith only [hX,hH]

/-- Removal gain at one percent occupancy relative to free ADP stock. -/
theorem scarce_removal (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7) (hh : y 7 ≤ 0.01 * y 0)
    {b : ℝ} (hb : 0 < b)
    (hd : 0 ≤ D) (ht : b * (M 0 - M 6) ≤ D) (hv : b * y 0 * M 4 ≤ R * B) (hB : 0 ≤ B) :
    b * M 6 ≤ 0.043 * (D + B) := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hE : 0 < E := by linarith only [he,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  have hR : 0 < R := by linarith only [hE,hr]
  let Q := k 9 + k 10 + m
  have hQ : 0 < Q := add_pos (add_pos (hk 9) (hk 10)) hm
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  have hkR : k 8 * R ≤ 0.043 * Q := by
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



/-- At large productive competition, the ADP pool can be controlled
relative to its own size even if its share of EnvZ tends to zero. -/
theorem BalanceRow.scarce_bounds (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R) (ho : 15 * m ≤ k 10)
    (hh : y 7 ≤ 0.01 * y 0) (hn : 100 * E ≤ n * y 0)
    (hB : 0 ≤ B) (hv : y 4 * B = M 4 + M 5)
    (hX : M 0 ≤ E * B) (hY : M 3 ≤ 2 * (E * B)) (hC : M 5 ≤ 3 * (E * B))
    (hj : j * M 5 ≤ 0.75 * (E * B)) (hT : M 2 ≤ 3 * (E * B)) :
    M 0 ≤ 0.764 * y 0 * B ∧ M 6 ≤ 0.064 * y 0 * B ∧
      ∀ v ∈ S, 0.73 * y 0 ≤ v 0 := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have ha := hy.1 0
  have ha' : y 0 ≤ E := by linarith only [he,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  have hr' : y 4 ≤ 0.76 * R := by linarith only [ht,hp,hy.1 5]
  have hV : 1 * y 0 * M 4 ≤ R * (0.76 * y 0 * B) := by
    linarith only [congrArg (fun t => y 0*t) hv,mul_nonneg ha.le (h 5).pos,
      mul_le_mul_of_nonneg_right hr' (mul_nonneg ha.le hB)]
  have hH : M 6 ≤ 0.4 * (E * B) := by
    have hi := scarce_removal hk hm hy hS h hr hp hh zero_lt_one
      (show 0 ≤ E * B by positivity) (by linarith only [hX,(h 6).pos]) hV (by positivity)
    linarith only [hi,mul_le_mul_of_nonneg_right ha' hB,mul_nonneg hE.le hB]
  have hgap : M 0 - M 6 ≤ 0.7 * y 0 * B := by
    have hi := q.stock_gap hk hm hE hy hS h hr hp' ho (by linarith only [hh,ha])
      hX hY hC hH hj hT
    apply le_of_mul_le_mul_left _ (mul_pos q.hn₀ hE)
    linarith only [hi,mul_le_mul_of_nonneg_right hn (mul_nonneg hE.le hB)]
  have h₆ : M 6 ≤ 0.064 * y 0 * B := by
    have hi := scarce_removal hk hm hy hS h hr hp hh zero_lt_one
      (show 0 ≤ 0.7 * y 0 * B by positivity) (by linarith only [hgap]) hV (by positivity)
    linarith only [hi,mul_nonneg ha.le hB]
  refine ⟨by linarith only [hgap,h₆],h₆,?_⟩
  have hcap : B ≤ 1.2 := by
    obtain ⟨x,hx,hx'⟩ := (h 4).attained
    obtain ⟨z,hz,hz'⟩ := (h 5).attained
    have tx : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
    have tz : z 0 + z 1 + z 2 + z 3 + z 5 + z 7 = E := congrFun (hS.totals z hz) 0
    have nx := hS.nonneg x hx
    have nz := hS.nonneg z hz
    have h₄ : M 4 ≤ 0.76 * R := by
      rw [← hx']
      norm_num [obs,Filters.read]
      rw [abs_le]
      constructor <;> linarith only [hp,hp',hr,hE,tx,nx 4,nx 5,nx 6,nx 7]
    have h₅ : M 5 ≤ E := by
      rw [← hz']
      norm_num [obs,Filters.read]
      rw [abs_le]
      constructor <;> linarith only [tz,he,nz 0,nz 1,nz 2,nz 3,nz 5,nz 7,
        hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
    apply le_of_mul_le_mul_left _ (hy.1 4)
    linarith only [h₄,h₅,hv,ht,hp',he,hr,hE,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]
  intro v hmem
  have hs := (q.cross_stock hk hm hE hy hS hr hp' ho hmem).1
  have tv : v 0 + v 1 + v 2 + v 3 + v 5 + v 7 = E := congrFun (hS.totals v hmem) 0
  have hu := (le_abs_self _).trans ((h 6).bound v hmem)
  norm_num [obs,Filters.read] at hu
  have h₇ : v 7 ≤ 0.087 * y 0 := by
    linarith only [hu,h₆,mul_le_mul_of_nonneg_left hcap ha.le,hh,ha]
  unfold outside at hs
  apply le_of_mul_le_mul_left _ q.hn₀
  linarith only [hs,hn,tv,hS.nonneg v hmem 0,hS.nonneg v hmem 7,
    mul_le_mul_of_nonneg_left h₇ q.hn₀.le,hE]

/-- At most a fifth of the sensor is free ADP-bound. Production and
transfer may be arbitrarily fast and their equilibrium split is unrestricted. -/
theorem scarce_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R) (hh : y 7 ≤ 0.01 * y 0)
    (ha : 5 * y 0 ≤ E) (hn : 100 * E ≤ loadRatio k m * y 0) :
    Global k m E R := by
  rcases le_total (k 10) (15 * m) with ho|ho
  · exact Copy.Center.Facet.catalytic hk hm hE hy hr (by linarith only [hr,hp]) hp'
      (by linarith only [hh,hy.1 0]) (Or.inr ho)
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
  obtain ⟨h₀,h₆,hl⟩ := q.scarce_bounds hk hm hE hy hS hu hr hp hp' ho hh hn
    hB hv' hX hY hC hj hT
  have hzero : U 6 = 0 := by
    rcases hB.eq_or_lt with he|he
    · rw [← he,mul_zero] at h₆
      exact le_antisymm h₆ (hu 6).pos
    exact (q.scarce_output hk hm hy hS hu hr hp' ha hh he hv' h₀ h₆ hY hC hj hl).elim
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


/-- Equal equilibrium amounts in the free and complexed donor forms. -/
def scarceState : State :=
  ![0.2,0.198,0.2,0.2,25.35,0.2,9.448,0.002]

/-- Vary the phosphate throughput while holding the sensor partition fixed. -/
def scarceRates (T : ℝ) : Fin 11 → ℝ :=
  ![1,0.402/0.198,(T+0.4)/0.198,1,T/0.2,T/(0.2*25.35),1,(T-0.4)/0.2,
    (T-9.846)/(0.2*9.448),1,(T-9.85)/0.002]

/-- Both branch rates and competition escape every ceiling with fixed
ADP release and fixed, positive concentrations in all eight states. -/
theorem scarce_family {T : ℝ} (hT : 201 ≤ T) :
    let y := scarceState
    let k := scarceRates T
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 35 y ∧ Global k 1 1 35 ∧
      y 6 + y 7 = 0.27 * 35 ∧ k 0 = 1 ∧ 0.402 * loadRatio k 1 = T ∧
      0.398 * cycleRate k 1 = T ∧ 0.4 * donorExit k 1 (y 4) = T - 0.4 ∧
      k 10 * y 7 = T - 9.85 := by
  intro y k
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> norm_num [k,scarceRates] <;> linarith only [hT]
  have hy : Growth.PositiveSteady k 1 1 35 y := by
    constructor
    · intro i; fin_cases i <;> norm_num [y,scarceState]
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> dsimp [y,k,scarceState,scarceRates] <;> ring
  have hn := (load_eq hk zero_lt_one hy).2.2.1
  have hn' : 0.402 * loadRatio k 1 = T := by
    change T / 0.2 * 0.2 = loadRatio k 1 * ((1 + 1) * 0.2 + 1 * 0.002) at hn
    rw [div_mul_cancel₀ _ (by norm_num)] at hn
    linarith only [hn]
  refine ⟨hk,hy,?_,by norm_num [y,scarceState],rfl,hn',?_,?_,?_⟩
  · apply scarce_global hk zero_lt_one zero_lt_one hy
    all_goals norm_num [y,scarceState]
    linarith only [hT,hn']
  · have hf := cycle_balance hk zero_lt_one hy
    change cycleRate k 1 * (0.198 + 0.2) = T / 0.2 * 0.2 at hf
    rw [div_mul_cancel₀ _ (by norm_num)] at hf
    linarith only [hf]
  · have hl := add_pos (add_pos (add_pos (mul_pos (hk 5) (hy.1 4)) (hk 6)) (hk 7)) zero_lt_one
    unfold donorExit
    rw [← mul_div_assoc,div_eq_iff hl.ne']
    dsimp [k,y,scarceRates,scarceState]
    ring
  dsimp [k,y,scarceRates,scarceState]
  ring

end LeanTheory.CRN.Design.Critical.Driven
