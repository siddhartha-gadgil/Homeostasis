/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenMixed

/-! # A bound on all sensor outside the ADP stock -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}

/-- The sensor correction lies between zero and the non-ADP stock. -/
theorem Mix.range (q : Mix k m y n γ θ j l w β) {x : State} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ mixed n γ θ j l x + n * (x 0 + x 7) ∧
    mixed n γ θ j l x + n * (x 0 + x 7) ≤ x 1 + x 2 + x 3 + x 5 := by
  have hi : 0 ≤ x 3 + x 5 - j * x 5 := by
    linarith only [hx 3,mul_le_mul_of_nonneg_right q.j1 (hx 5)]
  unfold mixed
  constructor
  · linarith only [mul_nonneg q.ht hi,mul_le_mul_of_nonneg_right q.lg (hx 2)]
  linarith only [mul_le_mul_of_nonneg_right q.t1 hi,mul_nonneg q.hj (hx 5),
    mul_le_mul_of_nonneg_right q.g1 (hx 2),mul_nonneg q.hl (hx 2),hx 1]

theorem Mix.general_reserve (q : Mix k m y n γ θ j l w β)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (hr : 35 * E ≤ R) (hl : 0.24 * R ≤ y 6 + y 7) (hp : y 6 + y 7 ≤ 0.30 * R)
    (ha : E ≤ 1.01 * y 0) (hn : 0 < n) {c : ℝ}
    (hc₀ : 1.46 * (1 + n) ≤ c * n) (ho : n * m ≤ k 10)
    {x : State} (hx : x ∈ S) :
    x 1 + x 2 + x 3 + x 5 ≤ c * (y 1 + y 2 + y 3 + y 5) := by
  let δ := (k 10 - n * m) / (k 9 + k 10 + m)
  have hn₀ : 0 < n := by linarith only [hn]
  have hK := add_pos (add_pos (hk 9) (hk 10)) hm
  have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr ho) hK.le
  have hδ' : δ ≤ 1 := (div_le_one hK).mpr (by linarith only [hk 9,hm,mul_pos hn₀ hm])
  have hd : δ * (k 9 + k 10 + m) = k 10 - n * m := div_mul_cancel₀ _ hK.ne'
  obtain ⟨z,hz,hmax⟩ := hS.compact.exists_isMaxOn ⟨x,hx⟩
    (show Continuous (mixed n γ θ j l) by unfold mixed; fun_prop).continuousOn
  obtain ⟨u,hu,hu',hs⟩ := mixed_peak hS hz n γ θ j l
  obtain ⟨v,hv,hv',hs'⟩ := peak_linear hS hu (high n γ δ) (by unfold high; fun_prop) (by
    intro p r h
    have h' := hasDerivAt_pi.mp h
    exact ((((((h' 3).add (h' 5)).add (h' 6)).add (h' 7)).add
      ((h' 2).const_mul γ)).sub (((h' 0).add (h' 7)).const_mul n)).sub ((h' 7).const_mul δ))
  have nv := hS.nonneg v hv
  have nu := hS.nonneg u hu
  have ev : v 0 + v 1 + v 2 + v 3 + v 5 + v 7 = E := congrFun (hS.totals v hv) 0
  have eu : u 0 + u 1 + u 2 + u 3 + u 5 + u 7 = E := congrFun (hS.totals u hu) 0
  have ex : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals x hx) 0
  have tr : u 4 + u 5 + u 6 + u 7 = R := congrFun (hS.totals u hu) 1
  have ty : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hv₀ : v 0 ≤ 1.2 * y 0 := by
    linarith only [ev,ha,hE,nv 1,nv 2,nv 3,nv 5,nv 7]
  have hy' := high_limit hm hE hy hr hp nv hv₀ q.hn q.hg hd (mul_nonneg hδ (hk 8).le) hs'
  have hi : high n γ δ v ≤ mixed n γ θ j l v + v 6 + E := by
    unfold high mixed
    have h₁ : 0 ≤ v 3 + v 5 - j * v 5 := by
      linarith only [nv 3,mul_le_mul_of_nonneg_right q.j1 (nv 5)]
    linarith only [ev,nv 0,nv 1,mul_nonneg hδ (nv 7),mul_nonneg q.ht h₁,
      mul_le_mul_of_nonneg_right (q.lg.trans q.g1) (nv 2)]
  have hj : mixed n γ θ j l u + u 6 ≤ high n γ δ u := by
    unfold high mixed
    linarith only [mul_le_mul_of_nonneg_right q.t1 (add_nonneg (nu 3) (nu 5)),
      mul_nonneg (mul_nonneg q.ht q.hj) (nu 5),mul_nonneg q.hl (nu 2),
      mul_le_mul_of_nonneg_right hδ' (nu 7)]
  have hfloor : 0.70 * y 4 ≤ u 4 := by
    linarith only [hj,hv',hi,(hmax hv).trans hu',hy',tr,ty,eu,nu 0,nu 1,nu 2,nu 3,
      hr,hE,hy.1 5,hl]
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
  have hA : A ≤ 1.46 * D := by
    have hu₀ : u 3 ≤ A := by unfold A; linarith only [nu 1,nu 2,nu 5]
    have hq : θ * j * k 5 * y 4 ≤ w := by
      linarith only [q.wu,mul_nonneg q.ht hm.le]
    have hc : 0.7 * w * A ≤ n * (k 0 + m) * (u 0 + u 7) := by
      unfold A at *
      linarith only [hs,mul_le_mul_of_nonneg_left hfloor
        (mul_nonneg (mul_nonneg (mul_nonneg q.ht q.hj) (hk 5).le) (nu 3)),
        mul_le_mul_of_nonneg_right hq (nu 3),mul_le_mul_of_nonneg_left hu₀ q.hw.le,
        mul_nonneg (mul_pos hn₀ (hk 0)).le (nu 7)]
    apply le_of_mul_le_mul_left _ q.hw
    have h₁ : u 0 + u 7 ≤ 1.01 * y 0 := by
      linarith only [eu,nu 1,nu 2,nu 3,nu 5,ha]
    linarith only [hb,hc,mul_le_mul_of_nonneg_left h₁ (mul_pos hn₀ (add_pos (hk 0) hm)).le,
      mul_pos q.hw hD]
  apply le_of_mul_le_mul_left _ hn₀
  unfold A D at *
  linarith only [(hmax hx).trans hu',(q.range (hS.nonneg x hx)).1,(q.range nu).2,hA,
    mul_le_mul_of_nonneg_left hA hn₀.le,congrArg (fun t => n * t) eu,
    congrArg (fun t => n * t) ex,mul_le_mul_of_nonneg_right hc₀ hD.le]

theorem Mix.reserve (q : Mix k m y n γ θ j l w β)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (hr : 35 * E ≤ R) (hl : 0.24 * R ≤ y 6 + y 7) (hp : y 6 + y 7 ≤ 0.30 * R)
    (ha : E ≤ 1.01 * y 0) (hn : 500 ≤ n) (ho : n * m ≤ k 10)
    {x : State} (hx : x ∈ S) :
    x 1 + x 2 + x 3 + x 5 ≤ 1.5 * (y 1 + y 2 + y 3 + y 5) := by
  exact q.general_reserve hk hm hE hy hS hr hl hp ha (by linarith only [hn])
    (by linarith only [hn]) ho hx

end LeanTheory.CRN.Design.Critical.Driven
