/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenCoupledStock

/-! # A ceiling for the free regulator output -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}
variable {s δ D : ℝ}

/-- The correction due to removal is controlled by dilution. -/
theorem BalanceRow.weight_cap (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (ho : 15 * m ≤ k 10) :
    δ * E ≤ E + (E + 0.30 * R) / 15 := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  let Q := k 9 + k 10 + m
  have hQ : 0 < Q := add_pos (add_pos (hk 9) (hk 10)) hm
  have h₁ : 15 * m ≤ Q := by unfold Q; linarith only [hk 9,ho,hm]
  have h₂ : k 10 ≤ Q := by unfold Q; linarith only [hk 9,hm]
  have hu : y 3 + y 5 ≤ E := by linarith only [he,hy.1 0,hy.1 1,hy.1 2,hy.1 7]
  have hi : δ * E ≤ E + (E + 0.30 * R) / 15 := by
    apply le_of_mul_le_mul_left _ hQ
    have hc : δ * Q ≤ k 10 + s * w := q.cost
    linarith only [mul_le_mul_of_nonneg_right hc hE.le,q.total,
      mul_le_mul_of_nonneg_right h₂ hE.le,mul_le_mul_of_nonneg_left hu hm.le,
      mul_le_mul_of_nonneg_left hp hm.le,mul_le_mul_of_nonneg_right h₁
        (show 0 ≤ E + 0.30 * R by linarith only [hr,hE])]
  exact hi

/-- Moderate competition bounds free output throughout a compact core. -/
theorem BalanceRow.free_cap (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (ho : 15 * m ≤ k 10) (hn : n ≤ 7)
    {x : State} (hx : x ∈ S) : x 6 ≤ 0.61 * R := by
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
  let c := (1-s)*n
  let a := s*θ
  let b := s*l+(1-s)*γ
  have ha : 0 ≤ a := mul_nonneg q.hs q.ht
  have ha' : a ≤ 1 := (mul_le_of_le_one_left q.ht q.s1).trans q.t1
  have hb : 0 ≤ b := add_nonneg (mul_nonneg q.hs q.hl)
    (mul_nonneg (sub_nonneg.mpr q.s1) (q.hl.trans q.lg))
  have hb' : b ≤ 1 := by
    unfold b
    linarith only [q.g1,mul_le_mul_of_nonneg_left q.lg q.hs]
  have hc : 0 ≤ c := mul_nonneg (sub_nonneg.mpr q.s1) q.hn₀.le
  have hc' : c ≤ 7 := (mul_le_of_le_one_left q.hn₀.le (by linarith only [q.hs])).trans hn
  have eq (z : State) : L z = z 6 + z 7 - δ*z 7 + (1-a)*(z 3+z 5) +
      a*j*z 5 + b*z 2 - c*(z 0+z 7) := by
    unfold L balancedRow mixed residual a b c
    ring
  have hhi : L u ≤ u 6 + E := by
    rw [eq]
    linarith only [huE,nu 0,nu 1,mul_nonneg q.hd (nu 7),
      mul_nonneg hc (add_nonneg (nu 0) (nu 7)),mul_nonneg ha (nu 3),
      mul_le_mul_of_nonneg_right q.j1 (mul_nonneg ha (nu 5)),
      mul_le_mul_of_nonneg_right hb' (nu 2)]
  have hlo : x 6 - δ*E - 7*E ≤ L x := by
    rw [eq]
    have hx' : x 0 + x 7 ≤ E := by linarith only [hxE,nx 1,nx 2,nx 3,nx 5]
    linarith only [nx 7,mul_nonneg (sub_nonneg.mpr ha') (add_nonneg (nx 3) (nx 5)),
      mul_nonneg (mul_nonneg ha q.hj) (nx 5),mul_nonneg hb (nx 2),
      mul_le_mul_of_nonneg_left (show x 7 ≤ E by linarith only [hx',nx 0]) q.hd,
      mul_le_mul hc' hx' (add_nonneg (nx 0) (nx 7)) (by norm_num)]
  linarith only [hu',hhi,hlo,h₆,q.weight_cap hk hm hE hy hr hp ho,hr,hp,hE]

end LeanTheory.CRN.Design.Critical.Driven
