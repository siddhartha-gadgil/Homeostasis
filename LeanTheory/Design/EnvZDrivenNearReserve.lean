/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenPassageFamily

/-! # Joint budget for sensor outside the free ADP state -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}


/-- Choose a correction even when dilution of the ADP stock exceeds catalysis. -/
theorem Mix.cap (q : Mix k m y n γ θ j l w β)
    (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (ha : E ≤ 1.06 * y 0) (hn : 0 < n) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧ ∀ v : State, (∀ i, 0 ≤ v i) → v 0 + v 7 ≤ E →
      high n γ δ (velocity k m E R v) = 0 →
      v 6 ≤ 1.13 * (y 3 + y 5 + y 6 + y 7) := by
  have ht : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hP := add_pos (add_pos (add_pos (hy.1 3) (hy.1 5)) (hy.1 6)) (hy.1 7)
  rcases le_total (n * m) (k 10) with ho|ho
  · let δ := (k 10 - n * m) / (k 9 + k 10 + m)
    have hK := add_pos (add_pos (hk 9) (hk 10)) hm
    have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr ho) hK.le
    have hd : δ * (k 9 + k 10 + m) = k 10 - n * m := div_mul_cancel₀ _ hK.ne'
    refine ⟨δ,hδ,(div_le_one hK).mpr (by linarith only [hk 9,hm,mul_pos hn hm]),?_⟩
    intro v hv h₀ hs
    have hz := high_speed (E := E) (R := R) q.hn q.hg hd y
    rw [show velocity k m E R y = 0 from funext hy.2,show high n γ δ 0 = 0 by simp [high]] at hz
    rw [high_speed q.hn q.hg hd] at hs
    by_contra! h
    have hc : y 6 ≤ v 6 := by linarith only [h,hy.1 3,hy.1 5,hy.1 6,hy.1 7]
    have hi : v 0 ≤ 1.06 * y 0 := by linarith only [h₀,ha,hv 7]
    apply not_lt_of_ge (show v 6 ≤ 1.13 * (y 3 + y 5 + y 6 + y 7) from ?_) h
    apply le_of_mul_le_mul_left _ (mul_pos hm (hy.1 0))
    linarith only [congrArg (fun t => t * v 0) hz,congrArg (fun t => t * y 0) hs,
      mul_le_mul_of_nonneg_left hc (mul_nonneg (mul_nonneg (mul_nonneg hδ (hk 8).le)
        (hv 0)) (hy.1 0).le),mul_le_mul_of_nonneg_left hi (mul_pos hm hP).le,
      mul_nonneg (mul_pos hm (hy.1 0)).le (add_nonneg (add_nonneg (hv 3) (hv 5)) (hv 7)),
      mul_pos (mul_pos hm (hy.1 0)) hP]
  refine ⟨0,le_rfl,zero_le_one,?_⟩
  intro v hv h₀ hs
  have he (x : State) : high n γ 0 (velocity k m E R x) =
      n * (k 0 + m) * x 0 + (n*m-k 10) * x 7 - m * (x 3+x 5+x 6+x 7) := by
    norm_num [high,velocity,envz_field]
    linarith only [congrArg (fun t => t * x 1) q.hn,congrArg (fun t => t * x 2) q.hg]
  have hz := he y
  rw [show velocity k m E R y = 0 from funext hy.2,show high n γ 0 0 = 0 by simp [high]] at hz
  rw [he] at hs
  apply le_of_mul_le_mul_left _ hm
  linarith only [hs,hz,mul_nonneg (sub_nonneg.mpr ho) (hy.1 7).le,
    mul_le_mul_of_nonneg_left (h₀.trans ha) (mul_pos hn (add_pos (hk 0) hm)).le,
    mul_nonneg (mul_pos hn (hk 0)).le (hv 7),mul_nonneg (hk 10).le (hv 7),
    mul_nonneg hm.le (add_nonneg (add_nonneg (hv 3) (hv 5)) (hv 7)),mul_pos hm hP]

theorem Mix.near_reserve (q : Mix k m y n γ θ j l w β)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (ha : E ≤ 1.06 * y 0) (hn : 0 < n) {c : ℝ}
    (hc₀ : 1.25 * (1 + n) ≤ c * n)
    {x : State} (hx : x ∈ S) :
    x 1 + x 2 + x 3 + x 5 ≤ c * (y 1 + y 2 + y 3 + y 5) := by
  have hn₀ := hn
  obtain ⟨δ,hδ,hδ',hcap⟩ := q.cap hk hm hy ha hn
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
  have hy' := hcap v nv (by linarith only [ev,nv 1,nv 2,nv 3,nv 5]) hs'
  have et : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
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
  have hfloor : 0.85 * y 4 ≤ u 4 := by
    linarith only [hj,hv',hi,(hmax hv).trans hu',hy',tr,ty,eu,nu 0,nu 1,nu 2,nu 3,
      hr,hE,hy.1 5,hp,ha,et,hy.1 1,hy.1 2,hy.1 7]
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
  have hA : A ≤ 1.25 * D := by
    have hu₀ : u 3 ≤ A := by unfold A; linarith only [nu 1,nu 2,nu 5]
    have hq : θ * j * k 5 * y 4 ≤ w := by
      linarith only [q.wu,mul_nonneg q.ht hm.le]
    have hc : 0.85 * w * A ≤ n * (k 0 + m) * (u 0 + u 7) := by
      unfold A at *
      linarith only [hs,mul_le_mul_of_nonneg_left hfloor
        (mul_nonneg (mul_nonneg (mul_nonneg q.ht q.hj) (hk 5).le) (nu 3)),
        mul_le_mul_of_nonneg_right hq (nu 3),mul_le_mul_of_nonneg_left hu₀ q.hw.le,
        mul_nonneg (mul_pos hn₀ (hk 0)).le (nu 7)]
    apply le_of_mul_le_mul_left _ q.hw
    have h₁ : u 0 + u 7 ≤ 1.06 * y 0 := by
      linarith only [eu,nu 1,nu 2,nu 3,nu 5,ha]
    linarith only [hb,hc,mul_le_mul_of_nonneg_left h₁ (mul_pos hn₀ (add_pos (hk 0) hm)).le,
      mul_pos q.hw hD]
  apply le_of_mul_le_mul_left _ hn₀
  unfold A D at *
  linarith only [(hmax hx).trans hu',(q.range (hS.nonneg x hx)).1,(q.range nu).2,hA,
    mul_le_mul_of_nonneg_left hA hn₀.le,congrArg (fun t => n * t) eu,
    congrArg (fun t => n * t) ex,mul_le_mul_of_nonneg_right hc₀ hD.le]

end LeanTheory.CRN.Design.Critical.Driven
