/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZTentDecay
public import LeanTheory.Design.EnvZPoolBarrier

/-! # Feedback bounds for the compensated output and the sensor cuts -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Tent

open Phase Sensor Set Filter

variable {q : Chain} {O m E R D : ℝ} {y x : State}

def span (l : Potential q O) (E : ℝ) := (2 + l.a + l.extra) * E

theorem span_pos (l : Potential q O) (ho : 0 ≤ O) (hE : 0 < E) : 0 < span l E := by
  have ha := (l.bounds ho).1
  have hd : 0 ≤ l.extra := le_max_left _ _
  unfold span
  positivity

def Window (l : Potential q O) (y x : State) (B : ℝ) :=
  |l.L x - l.L y| ≤ B ∧ |l.M x - l.M y| ≤ B

theorem window (l : Potential q O) (ho : 0 ≤ O) (hK : O ≤ q.K)
    (hy : ∀ i, 0 ≤ y i) (hx : ∀ i, 0 ≤ x i)
    (ht : envzCons y = ![E, R]) {P : ℝ} (hu : envzCons x = ![E, P]) :
    Window l y x (span l E) := by
  obtain ⟨ha,hb,hc,hd,_⟩ := l.range ho hK y hy ht
  obtain ⟨he,hf,hg,hh,_⟩ := l.range ho hK x hx hu
  unfold Window span Potential.M
  unfold boundPool at hc hd hg hh
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith

theorem relative_window (l : Potential q O) (ho : 0 ≤ O) (hK : O ≤ q.K)
    (hy : ∀ i, 0 < y i) (ht : envzCons y = ![E, R]) (hx : envzCons x = ![E, R])
    (hE : 0 < E) (hD : 0 ≤ D) (hd : Controlled E D y x) :
    Window l y x (span l E * D) := by
  let z : State := fun i => x i - y i + D * y i
  let u : State := ![z 0,z 1,z 2,z 3,0,z 5,0,z 7]
  have hp (i : Label) := (abs_le.mp (hd.relative hE hD hy ht hx i)).1
  have hu : ∀ i, 0 ≤ u i := by
    have hn (i : Label) : 0 ≤ pool x i - pool y i + D * pool y i := by linarith only [hp i]
    intro i
    fin_cases i
    · exact hn 0
    · exact hn 1
    · exact hn 2
    · exact hn 3
    · exact le_rfl
    · exact hn 4
    · exact le_rfl
    · exact hn 5
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun hx 0
  have he' : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun ht 0
  have hut : envzCons u = ![D * E, u 5 + u 7] := by
    funext i
    fin_cases i <;> norm_num [envzCons,u,z]
    linarith only [he,he',congrArg (fun v => D * v) he']
  have hyt : envzCons (D • y) = ![D * E,D * R] := by
    rw [map_smul,ht]
    funext i
    fin_cases i <;> rfl
  have hw := window (y := D • y) l ho hK (fun i => mul_nonneg hD (hy i).le) hu hyt hut
  have h₁ : l.L u - l.L (D • y) = l.L x - l.L y := by
    norm_num [Potential.L,u,z]
    ring
  have h₂ : l.M u - l.M (D • y) = l.M x - l.M y := by
    norm_num [Potential.M,Potential.L,u,z]
    ring
  unfold Window at hw
  rw [h₁,h₂,show span l (D * E) = span l E * D by unfold span; ring] at hw
  exact hw

theorem free_pools (l : Potential q O) {B : ℝ}
    (ht : envzCons y = ![E, R]) (hx : envzCons x = ![E, R])
    (h : Window l y x B) (hw : |l.W x - l.W y| ≤ B) :
    |x 6 - y 6| ≤ 2 * B ∧ |x 4 - y 4| ≤ 2 * B := by
  have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun hx 1
  have hr' : y 4 + y 5 + y 6 + y 7 = R := congrFun ht 1
  obtain ⟨ha,hb⟩ := h
  unfold Potential.W at hw
  unfold Potential.M at hb
  rw [abs_le] at hw ha hb
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith


private theorem product_bound {u v X Y B : ℝ} (hD : 0 ≤ D) (hv : 0 < v)
    (hu : 0 ≤ u) (hx : |u - v| ≤ D * v) (hc : 1024 * B ≤ Y)
    (h₁ : |X - Y| ≤ 2 * B) (h₂ : |X - Y| ≤ 2 * (B * D)) :
    |u * (X - Y)| ≤ D / 256 * v * Y := by
  rw [abs_mul,abs_of_nonneg hu]
  have hh : u ≤ v + D * v := by linarith only [(abs_le.mp hx).2]
  linarith only [mul_le_mul_of_nonneg_right hh (abs_nonneg (X - Y)),
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg hD hv.le),mul_le_mul_of_nonneg_left h₂ hv.le,
    mul_le_mul_of_nonneg_left hc (mul_nonneg hD hv.le)]

theorem exposure (l : Potential q O) (ho : 0 ≤ O) (hK : O ≤ q.K)
    (hy : ∀ i, 0 < y i) (ht : envzCons y = ![E, R])
    (hn : ∀ i, 0 ≤ x i) (hx : envzCons x = ![E, R])
    (hE : 0 < E) (hD : 0 ≤ D) (hd : Controlled E D y x)
    (hc : 1024 * span l E ≤ min (y 4) (y 6))
    (hw : |l.W x - l.W y| ≤ span l E) (hw' : |l.W x - l.W y| ≤ span l E * D) :
    Exposure y x (D / 256) := by
  have hr := hd.relative hE hD hy ht hx
  have ha := free_pools l ht hx (window l ho hK (fun i => (hy i).le) hn ht hx) hw
  have hb := free_pools l ht hx (relative_window l ho hK hy ht hx hE hD hd) hw'
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hc
  exact ⟨product_bound hD (hy 3) (hn 3) (hr 3) h₁ ha.2 hb.2,
    product_bound hD (hy 0) (hn 0) (hr 0) h₂ ha.1 hb.1⟩

variable {k : Fin 11 → ℝ}

/-- The compensated output decays at least at the dilution rate whenever
it is at least as far from equilibrium as either sensor correction. -/
theorem restoring (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (l : Potential (freeze k y hk hy.1) (k 10))
    (hn : ∀ i, 0 ≤ x i) (hx : envzCons x = ![E, R]) {B : ℝ}
    (h : Window l y x B) (hb : B ≤ |l.W x - l.W y|) :
    (l.W x - l.W y) * l.W (velocity k m E R x) ≤ -m * (l.W x - l.W y)^2 := by
  have ht := equilibrium_totals hm y hy.2
  have ha := potential_balance k m E R y x hk hy.1 l hx
  rw [potential_rate k m E R y hk hy l ht] at ha
  have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun hx 1
  have hr' : y 4 + y 5 + y 6 + y 7 = R := congrFun ht 1
  have hp := mul_nonneg (mul_nonneg (hk 8).le (div_nonneg (add_nonneg (hk 10).le l.nonneg)
    (add_pos (hk 9) (hk 10)).le)) (hn 0)
  have hq := div_nonneg (mul_nonneg l.nonneg (hn 3)) (hy.1 4).le
  obtain ⟨h₁,h₂⟩ := h
  unfold Potential.M at h₂
  rw [abs_le] at h₁ h₂
  let z := l.W x - l.W y
  have he : z = x 6 - l.L x - (y 6 - l.L y) := rfl
  change B ≤ |z| at hb
  have hs : 0 ≤ z * (x 6 - y 6) ∧ z * (x 4 - y 4) ≤ 0 := by
    rcases le_total 0 z with hz|hz
    · rw [abs_of_nonneg hz] at hb
      exact ⟨mul_nonneg hz (by linarith),mul_nonpos_of_nonneg_of_nonpos hz (by linarith)⟩
    rw [abs_of_nonpos hz] at hb
    exact ⟨mul_nonneg_of_nonpos_of_nonpos hz (by linarith),
      mul_nonpos_of_nonpos_of_nonneg hz (by linarith)⟩
  have h₃ := mul_nonneg hp hs.1
  have h₄ := mul_nonpos_of_nonneg_of_nonpos hq hs.2
  unfold z at h₃ h₄
  linarith only [h₃,h₄,congrArg (fun v => (l.W x - l.W y) * v) ha]

end LeanTheory.CRN.Design.Critical.Tent
