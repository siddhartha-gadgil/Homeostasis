/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZLiftedCore

/-! # Removal-adjusted sensor and regulator coordinates -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Lifted

open Phase Sensor Filters Damping Driven Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {T : Set Point} {y : State}

def weight (k : Fin 11 → ℝ) (b : ℝ) (i : Row) : ℝ :=
  if i = 0 then 1 + Sensor.ratio k * b else 1

def row (k : Fin 11 → ℝ) (b : ℝ) (y : State) (i : Row) (p : Point) :=
  value k y i p.1 + weight k b i * p.2

def motion (k : Fin 11 → ℝ) (m b : ℝ) (y x : State) (u : Row → ℝ) (e : ℝ) : Row → ℝ :=
  let q := productive k
  let α := Sensor.ratio k
  ![k 0 * (u 1 - u 0) + α * (k 0 * b * e + (b * k 10 - k 0) * (u 5 - e)) - m * u 0,
    k 1 * (u 0 - u 1) + k 2 * k 3 / (k 3 + k 4) * (u 2 - u 1) +
      q * (u 3 - u 1) - q * b * e - m * u 1,
    (k 3 + k 4) * (u 1 - u 2) - m * u 2,
    k 7 * (u 4 - u 3) - m * u 3,
    k 5 * x 4 * (u 2 - u 4) + k 5 * y 3 * (e - u 4) + k 6 * (u 3 - u 4) - m * u 4,
    k 8 * x 6 * ((u 1 - u 0 + α * b * e) / α - (u 5 - e)) +
      k 8 * y 0 * (u 3 - u 5) - k 9 * (u 5 - e) - m * u 5]

theorem motion_eq (hk : ∀ i, 0 < k i) (m b : ℝ) (x y : State) (u : Row → ℝ)
    (e : ℝ) (i : Row) :
    Driven.drift k m y x u i + weight k b i * (k 10 * u 5 - m * e) =
      motion k m b y x (fun j => u j + weight k b j * e) e i := by
  fin_cases i <;> norm_num [Driven.drift,weight,motion] <;>
    first | ring1 | linear_combination -b * e * (Driven.supply hk)

/-- Each lifted row has the asserted derivative on a complete trajectory. -/
theorem row_deriv (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    {p : Point} (hp : p ∈ T) {g : ℝ → Point} (hd : HasDerivAt g (field k m E R y p) 0)
    (b : ℝ) (i : Row) : HasDerivAt (fun t => row k b y i (g t))
      (motion k m b y p.1 (fun j => row k b y j p) p.2 i) 0 := by
  have ds : HasDerivAt (fun t => (g t).2) (field k m E R y p).2 0 := hd.snd
  have ht := (tangent (k := k) (y := y) i hd.fst).add (ds.const_mul (weight k b i))
  have he := coordinates hk hm hy hT.base p.1 ⟨p,hp,rfl⟩
  change HasDerivAt (fun t => row k b y i (g t))
    (changeRows k (fun j => Filters.speed k m E R j p.1) i +
      weight k b i * (k 10 * value k y 5 p.1 - m * p.2)) 0 at ht
  rw [he,motion_eq hk] at ht
  exact ht

theorem row_cont (k : Fin 11 → ℝ) (b : ℝ) (y : State) (i : Row) :
    Continuous (row k b y i) := by
  change Continuous (fun p => row k b y i p)
  fin_cases i <;> norm_num [row,value,changeRows,obs,Filters.read] <;> fun_prop

theorem row_peaks (hT : Bundle k m E R y T) (hne : T.Nonempty) (b : ℝ) :
    ∃ M : Row → ℝ, ∀ i, Peak T (row k b y i) (M i) := by
  choose M h using fun i => peak hT.compact hne (row_cont k b y i).continuousOn
  exact ⟨M,h⟩

theorem neg_motion (k : Fin 11 → ℝ) (m b : ℝ) (y x : State) (u : Row → ℝ) (e : ℝ) (i : Row) :
    motion k m b y x (fun j => -u j) (-e) i = -motion k m b y x u e i := by
  fin_cases i <;> norm_num [motion] <;> ring

theorem oriented_row (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    {b L : ℝ} {M : Row → ℝ} (h : ∀ i, Peak T (row k b y i) (M i))
    (hb : ∀ p ∈ T, |p.2| ≤ L) (i : Row) :
    ∃ x ∈ Prod.fst '' T, ∃ u : Row → ℝ, ∃ e : ℝ, (∀ j, -M j ≤ u j ∧ u j ≤ M j) ∧
      -L ≤ e ∧ e ≤ L ∧ u i = M i ∧ motion k m b y x u e i = 0 := by
  obtain ⟨p,hp,he⟩ := (h i).attained
  obtain ⟨g,hg,hc,hd⟩ := hT.lift p hp
  have h₁ := hd 0
  rw [hg] at h₁
  have hz := stationary (u := row k b y i)
    (du := fun z => motion k m b y z.1 (fun j => row k b y j z) z.2 i)
    hp (fun z hz => ((h i).bound z hz).trans he.ge) g hg hc (row_deriv hk hm hy hT hp h₁ b i)
  have hh := abs_le.mp (hb p hp)
  refine ⟨p.1,⟨p,hp,rfl⟩,?_⟩
  rcases le_total 0 (row k b y i p) with h'|h'
  · exact ⟨fun j => row k b y j p,p.2,fun j => abs_le.mp ((h j).bound p hp),
      hh.1,hh.2,(abs_of_nonneg h').symm.trans he,hz⟩
  refine ⟨fun j => -row k b y j p,-p.2,fun j => abs_le.mp ?_,by linarith only [hh.2],
    by linarith only [hh.1],
    (abs_of_nonpos h').symm.trans he,?_⟩
  · rw [abs_neg]
    exact (h j).bound p hp
  exact (neg_motion k m b y p.1 (fun j => row k b y j p) p.2 i).trans (neg_eq_zero.mpr hz)


theorem filter_bound (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hT : Bundle k m E R y T) {b : ℝ} {M : Row → ℝ}
    (h : ∀ i, Peak T (row k b y i) (M i)) :
    ∀ p ∈ T, |p.2| ≤ k 10 * M 5 / (k 10 + m) := by
  obtain ⟨z,hz,_⟩ := (h 5).attained
  obtain ⟨L,hL⟩ := peak hT.compact ⟨z,hz⟩ (continuous_snd.continuousOn)
  obtain ⟨p,hp,he⟩ := hL.attained
  obtain ⟨g,hg,hc,hd⟩ := hT.lift p hp
  have ht := hd 0
  rw [hg] at ht
  have hs := stationary (u := Prod.snd) (du := fun z => (field k m E R y z).2)
    hp (fun z hz => (hL.bound z hz).trans he.ge) g hg hc ht.snd
  change k 10 * (p.1 7 - y 7) - m * p.2 = 0 at hs
  have hb := abs_le.mp ((h 5).bound p hp)
  norm_num [row,weight,value,changeRows,obs,Filters.read] at hb
  intro w hw
  apply (hL.bound w hw).trans
  rw [← he,le_div_iff₀ (add_pos (hk 10) hm)]
  rcases le_total 0 p.2 with h'|h'
  · rw [abs_of_nonneg h']
    linarith only [hs,mul_le_mul_of_nonneg_left hb.2 (hk 10).le]
  rw [abs_of_nonpos h']
  linarith only [hs,mul_le_mul_of_nonneg_left hb.1 (hk 10).le]

end LeanTheory.CRN.Design.Critical.Lifted
