/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZCopySupply

/-! # Propagation of small deficits along a directed edge -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy.Center

open Filter Set

/-- A compact set with simultaneous derivatives for two scalar readings. -/
structure Pair {α : Type*} [TopologicalSpace α] (S : Set α) (u v du dv : α → ℝ) : Prop where
  compact : IsCompact S
  first : ContinuousOn u S
  second : ContinuousOn v S
  path : ∀ x ∈ S, ∃ g : ℝ → α, g 0 = x ∧ (∀ t, g t ∈ S) ∧
    HasDerivAt (fun t => u (g t)) (du x) 0 ∧ HasDerivAt (fun t => v (g t)) (dv x) 0

variable {α : Type*} [TopologicalSpace α] {S : Set α} {u v du dv : α → ℝ}
  {M C J L ε a : ℝ}

theorem Pair.compare (p : Pair S u v du dv) (n : ℕ) (L b : ℝ)
    (h : ∀ x ∈ S, (↑(n + 1 : ℕ) : ℝ) * u x ^ n * du x = L * dv x →
      u x ^ (n + 1) - L * v x ≤ b) (x : α) (hx : x ∈ S) :
    u x ^ (n + 1) ≤ L * v x + b := by
  let F := fun z => u z ^ (n + 1) - L * v z
  have hc : ContinuousOn F S := (p.first.pow _).sub (continuousOn_const.mul p.second)
  obtain ⟨z,hz,hmax⟩ := p.compact.exists_isMaxOn ⟨x,hx⟩ hc
  obtain ⟨g,hg,hcl,h₁,h₂⟩ := p.path z hz
  have hl : IsLocalMax (fun t => F (g t)) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hg]
    exact hmax (hcl t)
  have hd := hl.hasDerivAt_eq_zero ((h₁.pow (n + 1)).sub (h₂.const_mul L))
  simp only [hg,Nat.add_sub_cancel] at hd
  exact sub_le_iff_le_add'.mp ((hmax hx).trans (h z hz (sub_eq_zero.mp hd)))

/-- A small recipient deficit forces a small source deficit even if the source
itself is only known to have bounded upward speed. -/
theorem Pair.upstream (p : Pair S u v du dv) (hM : 0 < M) (hL : 0 < L)
    (hJ : 0 ≤ J) (hε : 0 ≤ ε) (hl : 2 * C + J * M + 1 ≤ L * a)
    (hu : ∀ z ∈ S, 0 ≤ u z ∧ u z ≤ M) (hv : ∀ z ∈ S, 0 ≤ v z)
    (h₁ : ∀ z ∈ S, du z ≤ C) (h₂ : ∀ z ∈ S, a * u z - J * v z - ε ≤ dv z)
    (x : α) (hx : x ∈ S) : u x ^ 2 ≤ L * v x + M * L * ε := by
  refine p.compare 1 L _ ?_ x hx
  intro z hz hd
  norm_num at hd ⊢
  obtain ⟨hn,hb⟩ := hu z hz
  have hp : u z ^ 2 ≤ M * u z := by nlinarith only [mul_le_mul_of_nonneg_right hb hn]
  by_contra! h
  have hh : L * v z ≤ M * u z := by linarith only [h,hp,mul_nonneg (mul_pos hM hL).le hε]
  have he : u z ≤ L * ε := by
    linarith only [hd,mul_le_mul_of_nonneg_left (h₁ z hz) hn,
      mul_le_mul_of_nonneg_left (h₂ z hz) hL.le,mul_le_mul_of_nonneg_left hh hJ,
      mul_le_mul_of_nonneg_right hl hn]
  linarith only [h,hp,mul_le_mul_of_nonneg_left he hM.le,mul_nonneg hL.le (hv z hz)]

/-- For a stable driven deficit choose the power high enough to dominate
the fastest allowed recovery of the input. -/
theorem Pair.downstream (p : Pair S u v du dv) (n : ℕ) (hL : 0 < L)
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (ha : J + 2 ≤ (n + 1 : ℝ) * a)
    (hl : (n + 1 : ℝ) * M ^ n * C ≤ L)
    (hu : ∀ z ∈ S, 0 ≤ u z ∧ u z ≤ M) (hv : ∀ z ∈ S, 0 ≤ v z)
    (h₁ : ∀ z ∈ S, du z ≤ -a * u z + C * v z + ε)
    (h₂ : ∀ z ∈ S, -J * v z - ε ≤ dv z) (hJ : 0 ≤ J)
    (x : α) (hx : x ∈ S) :
    u x ^ (n + 1) ≤ L * v x + ((n + 1 : ℝ) * M ^ n + L) * ε := by
  refine p.compare n L _ ?_ x hx
  intro z hz hd
  rw [Nat.cast_add,Nat.cast_one] at hd
  obtain ⟨hn,hb⟩ := hu z hz
  have hn' : 0 ≤ (n + 1 : ℝ) := by positivity
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hb n) hn'
  have hq := mul_le_mul_of_nonneg_left (h₁ z hz) (mul_nonneg hn' (pow_nonneg hn n))
  have hr := mul_le_mul_of_nonneg_left (h₂ z hz) hL.le
  have hs := mul_le_mul_of_nonneg_right ha (pow_nonneg hn (n + 1))
  have ht := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hp hC).trans hl) (hv z hz)
  have he := mul_le_mul_of_nonneg_right hp hε
  have hm := hn.trans hb
  by_contra! h
  have h' : L * v z ≤ u z ^ (n + 1) := by
    linarith only [h,show 0 ≤ ((n + 1 : ℝ) * M ^ n + L) * ε by positivity]
  have hj := mul_le_mul_of_nonneg_left h' hJ
  rw [pow_succ] at h hs hj
  linarith only [hd,hq,hr,hs,ht,he,hj,h,mul_nonneg hL.le (hv z hz),
    mul_nonneg (pow_nonneg hn n) hn]


open Sensor

/-- Positive weights for the four rows downstream of Q in the centered equations. -/
structure Weights (k : Fin 11 → ℝ) where
  b : ℝ
  c : ℝ
  d : ℝ
  pos : 0 < b ∧ 0 < c ∧ 0 < d
  ab : b * k 0 = k 1 + k 1 * ratio k / 4
  ct : c * (k 3 + k 4) = k 2 * τ k + k 1 * ratio k / 4
  dh : d * (k 9 + k 10) = b * (k 8 * Growth.Y k) + k 1 * ratio k / 8

variable {k : Fin 11 → ℝ}

def weights (hk : ∀ i, 0 < k i) : Weights k := by
  have ha := hk 0
  have hb := hk 1
  have hc := hk 2
  have ht := add_pos (hk 3) (hk 4)
  have hh := add_pos (hk 9) (hk 10)
  have hs := mul_pos (hk 8) (Growth.Y_pos hk)
  obtain ⟨hr,hτ,_⟩ := coeff hk
  let b := (k 1 + k 1 * ratio k / 4) / k 0
  have hp : 0 < b := by unfold b; positivity
  exact ⟨b, (k 2 * τ k + k 1 * ratio k / 4) / (k 3 + k 4),
    (b * (k 8 * Growth.Y k) + k 1 * ratio k / 8) / (k 9 + k 10),
    ⟨hp,by positivity,by positivity⟩,div_mul_cancel₀ _ ha.ne',
    div_mul_cancel₀ _ ht.ne',div_mul_cancel₀ _ hh.ne'⟩

/-- A common decay estimate for every output fraction in the subthreshold interval.
Here q,z,r,t,h denote deficits in rows Q,Z,A,T,H, respectively. -/
theorem Weights.drain (w : Weights k) (hk : ∀ i, 0 < k i)
    {θ q z r t h : ℝ} (hu : θ ≤ 1) (hz : 0 ≤ z) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hh : 0 ≤ h) :
    k 1 * (r - z) + k 2 * τ k * (t - z) + k 1 * ratio k * (q - z) +
    w.b * (k 0 * (z - r) + k 8 * Growth.Y k * (h - θ * r)) +
    w.c * ((k 3 + k 4) * (z - t)) + w.d * ((k 9 + k 10) * (θ * r - h)) ≤
    k 1 * ratio k * q - k 1 * ratio k / 8 / (1 + w.b + w.c + w.d) *
      (z + w.b * r + w.c * t + w.d * h) := by
  obtain ⟨hb,hc,hd⟩ := w.pos
  have hp := mul_pos (hk 1) (coeff hk).1
  have hn : 0 < 1 + w.b + w.c + w.d := by positivity
  have hM : z + w.b * r + w.c * t + w.d * h ≤
      (1 + w.b + w.c + w.d) * (z + r + t + h) := by
    nlinarith only [hr,ht,hh,mul_nonneg hb.le (show 0 ≤ z + t + h by positivity),
      mul_nonneg hc.le (show 0 ≤ z + r + h by positivity),
      mul_nonneg hd.le (show 0 ≤ z + r + t by positivity)]
  have he := mul_le_mul_of_nonneg_left hM (div_pos (div_pos hp (by norm_num : (0:ℝ) < 8)) hn).le
  rw [← mul_assoc,div_mul_cancel₀ _ hn.ne'] at he
  linarith only [he,congrArg (fun x => x * (z - r)) w.ab,
    congrArg (fun x => x * (z - t)) w.ct,congrArg (fun x => x * (θ * r - h)) w.dh,
    mul_nonneg hp.le hz,mul_nonneg hp.le ht,
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hr hu) hp.le]

end LeanTheory.CRN.Design.Critical.Copy.Center
