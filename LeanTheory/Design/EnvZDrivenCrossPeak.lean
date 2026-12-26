/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenCycleRelease

/-! # Free regulator at a mixed sensor maximum -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}
variable {s δ D : ℝ}

/-- The balanced peak bounds the free regulator deficit at a maximum
of the mixed sensor observable, independently of the competition ratio. -/
theorem BalanceRow.mixed_floor (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (ho : 15 * m ≤ k 10)
    {x : State} (hx : x ∈ S)
    (hmax : ∀ v ∈ S, mixed n γ θ j l v ≤ mixed n γ θ j l x) :
    0.83 * y 4 ≤ x 4 := by
  let L := balancedRow n γ θ j l β s δ
  obtain ⟨u,hu,hu',hs⟩ := peak_linear hS hx L
      (by unfold L balancedRow residual mixed; fun_prop) (by
    intro g z h
    have h' := hasDerivAt_pi.mp h
    have hv := (((((h' 6).add (h' 7)).sub ((h' 7).const_mul β)).add
      (((h' 3).add (h' 5)).const_mul (1-θ))).add ((h' 5).const_mul (θ*j))).add
      ((h' 2).const_mul l)
    have hw := (((((h' 3).add (h' 5)).sub ((h' 5).const_mul j)).const_mul θ).add
      ((h' 2).const_mul (γ-l))).sub (((h' 0).add (h' 7)).const_mul n)
    exact (hv.add (hw.const_mul (1-s))).add ((h' 7).const_mul (β-δ)))
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hxE : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals x hx) 0
  have huE : u 0 + u 1 + u 2 + u 3 + u 5 + u 7 = E := congrFun (hS.totals u hu) 0
  have huR : u 4 + u 5 + u 6 + u 7 = R := congrFun (hS.totals u hu) 1
  have nu := hS.nonneg u hu
  have nx := hS.nonneg x hx
  have h₆ : u 6 ≤ y 6 + y 7 + E := by
    by_contra! hi
    unfold L at hs
    rw [q.drift R u huE] at hs
    have h₁ : u 4 - y 4 ≤ 0 := by
      linarith only [hi,ht,huR,he,nu 5,nu 7,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]
    have h₂ : 0 < u 3 + u 5 + u 6 + u 7 - (y 3 + y 5 + y 6 + y 7) := by
      linarith only [hi,he,nu 3,nu 5,nu 7,hy.1 0,hy.1 1,hy.1 2,hy.1 7]
    linarith only [hs,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg q.hs q.ht) q.hj) (hk 5).le) (nu 3)) h₁,
      mul_nonneg (mul_nonneg (mul_nonneg q.hd (hk 8).le) (nu 0))
        (show 0 ≤ u 6 - y 6 by linarith only [hi,hy.1 7,hE]),mul_pos hm h₂]
  have hxR : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  have hδ : δ*x 7 ≤ x 7 + (E+0.30*R)/15 := by
    rcases le_total δ 1 with hδ | hδ
    · linarith only [mul_le_mul_of_nonneg_right hδ (nx 7),hr,hE]
    have h₇ : x 7 ≤ E := by linarith only [hxE,nx 0,nx 1,nx 2,nx 3,nx 5]
    linarith only [q.weight_cap hk hm hE hy hr hp ho,
      mul_le_mul_of_nonneg_left h₇ (sub_nonneg.mpr hδ)]
  have htop : L u - (1-s)*mixed n γ θ j l u ≤ u 6 + E := by
    unfold L balancedRow residual
    linarith only [huE,nu 0,nu 1,mul_nonneg q.hd (nu 7),mul_nonneg q.ht (nu 3),
      mul_le_mul_of_nonneg_right q.j1 (mul_nonneg q.ht (nu 5)),
      mul_le_mul_of_nonneg_right (q.lg.trans q.g1) (nu 2)]
  have hbot : x 6 ≤ L x - (1-s)*mixed n γ θ j l x + (E+0.30*R)/15 := by
    unfold L balancedRow residual
    linarith only [hδ,mul_nonneg (sub_nonneg.mpr q.t1) (add_nonneg (nx 3) (nx 5)),
      mul_nonneg (mul_nonneg q.ht q.hj) (nx 5),mul_nonneg q.hl (nx 2)]
  have hmixed := mul_le_mul_of_nonneg_left (hmax u hu) (sub_nonneg.mpr q.s1)
  linarith only [hmixed,htop,hbot,hu',h₆,hxR,ht,hxE,nx 0,nx 1,nx 2,nx 3,hy.1 5,hr,hp,hE]

/-- A single mixed maximum controls both complementary sensor pools
throughout the core. The ADP estimate requires no occupancy hypothesis. -/
theorem BalanceRow.cross_stock (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (ho : 15 * m ≤ k 10) {x : State} (hx : x ∈ S) :
    0.83 * n * y 0 ≤ n * (x 0 + x 7) + outside x ∧
    (y 7 ≤ 0.04 * y 0 → n * outside x ≤ 1.254 * (1+n) * outside y) := by
  have hn₀ := q.hn₀
  obtain ⟨z,hz,hmax⟩ := hS.compact.exists_isMaxOn ⟨x,hx⟩
    (show Continuous (mixed n γ θ j l) by unfold mixed; fun_prop).continuousOn
  obtain ⟨u,hu,hu',hs⟩ := mixed_peak hS hz n γ θ j l
  have nu := hS.nonneg u hu
  have eu : u 0 + u 1 + u 2 + u 3 + u 5 + u 7 = E := congrFun (hS.totals u hu) 0
  have ex : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals x hx) 0
  have ey : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun (equilibrium_totals hm y hy.2) 0
  have hfloor := q.mixed_floor hk hm hE hy hS hr hp ho hu (fun _ hv => (hmax hv).trans hu')
  have h0 := q.stock (E := E) (R := R) y
  rw [show velocity k m E R y = 0 from funext hy.2,show mixed n γ θ j l 0 = 0 by
    simp [mixed]] at h0
  rw [q.stock] at hs
  let D := y 1 + y 2 + y 3 + y 5
  let A := u 1 + u 2 + u 3 + u 5
  have hD : 0 < D := add_pos (add_pos (add_pos (hy.1 1) (hy.1 2)) (hy.1 3)) (hy.1 5)
  have hb : n * (k 0 + m) * y 0 ≤ w * D := by
    unfold D
    linarith only [h0,mul_pos (mul_pos hn₀ hm) (hy.1 7)]
  have hu₀ : u 3 ≤ A := by unfold A; linarith only [nu 1,nu 2,nu 5]
  have hq : θ * j * k 5 * y 4 ≤ w := by
    linarith only [q.wu,mul_nonneg q.ht hm.le]
  have hc : 0.83 * w * A ≤ n * (k 0 + m) * (u 0 + u 7) := by
    unfold A at *
    linarith only [hs,mul_le_mul_of_nonneg_left hfloor
      (mul_nonneg (mul_nonneg (mul_nonneg q.ht q.hj) (hk 5).le) (nu 3)),
      mul_le_mul_of_nonneg_right hq (nu 3),mul_le_mul_of_nonneg_left hu₀ q.hw.le,
      mul_nonneg (mul_pos hn₀ (hk 0)).le (nu 7)]
  have hstock : 0.83 * y 0 ≤ u 0 + u 7 := by
    rcases le_total D A with hd | hd
    · apply le_of_mul_le_mul_left _ (mul_pos hn₀ (add_pos (hk 0) hm))
      linarith only [hc,hb,mul_le_mul_of_nonneg_left hd q.hw.le]
    unfold D A at hd
    linarith only [hd,ey,eu,hy.1 7,hy.1 0]
  have hcmp : n * (u 0 + u 7) ≤ n * (x 0 + x 7) + A := by
    unfold A
    linarith only [(hmax hx).trans hu',(q.range (hS.nonneg x hx)).1,(q.range nu).2]
  unfold outside
  constructor
  · rcases le_total (u 0 + u 7) (x 0 + x 7) with hh | hh
    · have nx := hS.nonneg x hx
      linarith only [mul_le_mul_of_nonneg_left (hstock.trans hh) hn₀.le,nx 1,nx 2,nx 3,nx 5]
    unfold A at hcmp
    linarith only [mul_le_mul_of_nonneg_left hstock hn₀.le,hcmp,hh,ex,eu]
  intro ha
  have hA : A ≤ 1.254 * D := by
    rcases le_total A D with hd | hd
    · linarith only [hd,hD]
    have h₁ : u 0 + u 7 ≤ 1.04 * y 0 := by
      unfold D A at hd
      linarith only [hd,eu,ey,ha]
    apply le_of_mul_le_mul_left _ q.hw
    linarith only [hb,hc,mul_le_mul_of_nonneg_left h₁ (mul_pos hn₀ (add_pos (hk 0) hm)).le,
      mul_pos q.hw hD]
  unfold A D at *
  linarith only [hcmp,hA,mul_le_mul_of_nonneg_left hA hn₀.le,
    congrArg (fun t => n*t) eu,congrArg (fun t => n*t) ex]

/-- At large competition even the uncomplexed ADP-bound sensor
has a positive lower bound independent of the donor partition. -/
theorem BalanceRow.cross_free (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (hr : 35 * E ≤ R) (hl : 0.24 * R ≤ y 6 + y 7) (hp : y 6 + y 7 ≤ 0.30 * R)
    (ho : 15 * m ≤ k 10) (hh : y 7 ≤ 0.04 * y 0) {x : State} (hx : x ∈ S) :
    0.5665 * n * y 0 ≤ n * x 0 + 1.17 * E := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hR : 0 < R := by linarith only [hE,hr]
  let Q := k 9 + k 10 + m
  have hQ : 0 < Q := add_pos (add_pos (hk 9) (hk 10)) hm
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  have hkR : k 8 * R ≤ 0.17 * Q := by
    have hy₆ : 0.236 * R ≤ y 6 := by
      linarith only [hr,hl,hh,he,hE,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
    apply le_of_mul_le_mul_right _ (hy.1 0)
    have hi := mul_le_mul_of_nonneg_left hh hQ.le
    unfold Q at hi ⊢
    linarith only [hi,h₇,mul_le_mul_of_nonneg_left hy₆ (mul_pos (hk 8) (hy.1 0)).le,
      mul_pos (mul_pos (hk 8) hR) (hy.1 0)]
  obtain ⟨z,hz,hmax⟩ := hS.compact.exists_isMaxOn ⟨x,hx⟩
    (show Continuous (fun u : State => u 7) by fun_prop).continuousOn
  obtain ⟨v,hv,hv',hs⟩ := peak_linear hS hz (fun u => u 7) (by fun_prop)
    (fun _ _ h => hasDerivAt_pi.mp h 7)
  have hn := q.hn₀
  have hv₇ (t) (ht : t ∈ S) : t 7 ≤ v 7 := (hmax ht).trans hv'
  have hvR : v 4 + v 5 + v 6 + v 7 = R := congrFun (hS.totals v hv) 1
  have nv := hS.nonneg v hv
  have hvh : v 7 ≤ 0.17 * v 0 := by
    apply le_of_mul_le_mul_left _ hQ
    have hb : v 6 ≤ R := by linarith only [hvR,nv 4,nv 5,nv 7]
    norm_num [velocity,envz_field] at hs
    unfold Q at hkR ⊢
    linarith only [hs,mul_le_mul_of_nonneg_right hkR (nv 0),
      mul_le_mul_of_nonneg_left hb (mul_nonneg (hk 8).le (nv 0))]
  obtain ⟨u,hu,hcmp,hstat⟩ := peak_linear hS hv (fun t => -mixed n γ θ j l t)
      (by unfold mixed; fun_prop) (by
    intro g t h
    have h' := hasDerivAt_pi.mp h
    exact ((((((h' 3).add (h' 5)).sub ((h' 5).const_mul j)).const_mul θ).add
      ((h' 2).const_mul (γ-l))).sub (((h' 0).add (h' 7)).const_mul n)).neg)
  have nu := hS.nonneg u hu
  have eu : u 0 + u 1 + u 2 + u 3 + u 5 + u 7 = E := congrFun (hS.totals u hu) 0
  have ev : v 0 + v 1 + v 2 + v 3 + v 5 + v 7 = E := congrFun (hS.totals v hv) 0
  have tr : u 4 + u 5 + u 6 + u 7 = R := congrFun (hS.totals u hu) 1
  have ty : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hcap : u 4 ≤ 1.49 * y 4 := by
    linarith only [tr,ty,hp,hr,hE,nu 5,nu 6,nu 7,he,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]
  have h0 := q.stock (E := E) (R := R) y
  rw [show velocity k m E R y = 0 from funext hy.2,show mixed n γ θ j l 0 = 0 by
    simp [mixed]] at h0
  rw [q.stock] at hstat
  have ha : u 0 ≤ 1.55 * y 0 := by
    rcases le_total (outside u) (outside y) with hd | hd
    · have hq : θ * j * k 5 * y 4 ≤ w := by
        linarith only [q.wu,mul_nonneg q.ht hm.le]
      have hi : n * (k 0 + m) * u 0 ≤ 1.49 * w * outside u := by
        unfold outside
        linarith only [hstat,mul_le_mul_of_nonneg_left hcap
          (mul_nonneg (mul_nonneg (mul_nonneg q.ht q.hj) (hk 5).le) (nu 3)),
          mul_le_mul_of_nonneg_right hq (nu 3),mul_nonneg (mul_pos hn hm).le (nu 7),
          mul_nonneg q.hw.le (add_nonneg (add_nonneg (nu 1) (nu 2)) (nu 5))]
      apply le_of_mul_le_mul_left _ (mul_pos hn (add_pos (hk 0) hm))
      unfold outside at hi hd
      linarith only [hi,h0,mul_le_mul_of_nonneg_left hd q.hw.le,
        mul_le_mul_of_nonneg_left hh (mul_pos hn hm).le,
        mul_pos (mul_pos hn (hk 0)) (hy.1 0),mul_pos (mul_pos hn hm) (hy.1 0)]
    unfold outside at hd
    linarith only [hd,eu,he,nu 7,hh,hy.1 0]
  have hv₀ : n * v 0 ≤ 1.55 * n * y 0 + E := by
    linarith only [hcmp,(q.range nu).1,(q.range nv).2,ev,nv 0,nv 7,
      mul_le_mul_of_nonneg_left ha hn.le,mul_le_mul_of_nonneg_left (hv₇ u hu) hn.le]
  have hstock := (q.cross_stock hk hm hE hy hS hr hp ho hx).1
  have ex : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals x hx) 0
  unfold outside at hstock
  linarith only [hstock,hv₀,ex,hS.nonneg x hx 0,hS.nonneg x hx 7,
    mul_le_mul_of_nonneg_left ((hv₇ x hx).trans hvh) hn.le]

/-- High productive competition keeps at least half the steady
free ADP-bound sensor available on a compact complete core. -/
theorem free_sensor_half (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (hr : 35 * E ≤ R) (hl : 0.24 * R ≤ y 6 + y 7) (hp : y 6 + y 7 ≤ 0.30 * R)
    (ho : 15 * m ≤ k 10) (hh : y 7 ≤ 0.04 * y 0)
    (hn : 18 * E ≤ loadRatio k m * y 0) {x : State} (hx : x ∈ S) :
    y 0 ≤ 2 * x 0 := by
  obtain ⟨γ,θ,j,l,w,β,s,δ,q⟩ := balanced_exists hk hm hy
  apply le_of_mul_le_mul_left _ q.hn₀
  linarith only [q.cross_free hk hm hE hy hS hr hl hp ho hh hx,hn,hE]

end LeanTheory.CRN.Design.Critical.Driven
