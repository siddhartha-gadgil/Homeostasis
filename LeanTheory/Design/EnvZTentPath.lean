/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZTentEnvelope

/-! # Exponential decay for abundant free regulator pools -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Tent

open Phase Sensor Set Filter
open scoped Topology

variable {k : Fin 11 → ℝ} {m E R a b D : ℝ} {y : State} {q : Chain} {O : ℝ}
  {g : ℝ → State}

structure Path (k : Fin 11 → ℝ) (m E R a b : ℝ) (g : ℝ → State) : Prop where
  nn : ∀ t ∈ Icc a b, ∀ i, 0 ≤ g t i
  totals : ∀ t ∈ Icc a b, envzCons (g t) = ![E, R]
  deriv : ∀ t ∈ Icc a b, HasDerivAt g (velocity k m E R (g t)) t

theorem entry (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (l : Potential (freeze k y hk hy.1) (k 10))
    (hab : a ≤ b) (p : Path k m E R a b g) :
    |l.W (g b) - l.W y| ≤ max (span l E) (Real.exp (-(m * (b-a))) * |l.W (g a) - l.W y|) := by
  let z := fun t => l.W (g t) - l.W y
  let e := fun t => Real.exp (m * (t-a))
  let v := fun t => l.W (velocity k m E R (g t))
  have he (t) : 0 < e t := Real.exp_pos _
  have hs := span_pos l (hk 10).le hE
  have hu := upper_barrier (fun t => (e t * z t)^2)
    (fun t => 2 * (e t * z t) * (e t * (m * z t + v t))) a b
    ((e b * span l E)^2) hab (by
      intro t ht
      have hd := (l.derivative _ _ t (hasDerivAt_pi.mp (p.deriv t ht))).sub_const (l.W y)
      have hh := (((hasDerivAt_id' t).sub_const a).const_mul m).exp
      unfold e z v
      convert (hh.mul hd).pow 2 using 1
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.mul_apply]
      ring) (by
      intro t ht hl
      have hle : e t ≤ e b := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hm.le)
      have hw : span l E ≤ |z t| := by
        by_contra! h
        have hh := mul_le_mul hle h.le (abs_nonneg _) (he b).le
        rw [← abs_of_pos (he t),← abs_mul] at hh
        exact hl.not_ge (sq_le_sq.mpr (hh.trans (le_abs_self _)))
      have h₁ := window l (hk 10).le (le_add_of_nonneg_left (hk 9).le)
        (fun i => (hy.1 i).le) (p.nn t ht) (equilibrium_totals hm y hy.2) (p.totals t ht)
      have h₂ : z t * v t ≤ -m * z t ^ 2 :=
        restoring hk hm hy l (p.nn t ht) (p.totals t ht) h₁ hw
      linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg (e t))])
  have ha : e a = 1 := by simp [e]
  rw [ha,one_mul] at hu
  change |z b| ≤ max _ (Real.exp _ * |z a|)
  rw [Real.exp_neg,← div_eq_inv_mul]
  rcases le_max_iff.mp hu with h|h
  · have hh := sq_le_sq.mp h
    rw [abs_mul,abs_of_pos (he b),abs_of_pos (mul_pos (he b) hs)] at hh
    exact le_max_of_le_left (le_of_mul_le_mul_left hh (he b))
  have hh := sq_le_sq.mp h
  rw [abs_mul,abs_of_pos (he b),mul_comm] at hh
  exact le_max_of_le_right ((le_div_iff₀ (he b)).mpr hh)

abbrev Face := Group ⊕ Bool

def read (l : Potential q O) (i : Face) (x : State) :=
  match i with
  | .inl s => mass (pool x) s
  | .inr true => l.W x
  | .inr false => -l.W x

def weight (l : Potential q O) (E : ℝ) (y : State) (i : Face) :=
  match i with
  | .inl s => cap E y s
  | .inr _ => span l E

def Tube (l : Potential q O) (E D : ℝ) (y x : State) :=
  Controlled E D y x ∧ |l.W x - l.W y| ≤ span l E * D

theorem tube_iff (l : Potential q O) (E D : ℝ) (y x : State) :
    Tube l E D y x ↔ ∀ i, read l i (x - y) ≤ D * weight l E y i := by
  have hw : l.W (x-y) = l.W x - l.W y := by simp [Potential.W,Potential.L]; ring
  constructor
  · rintro ⟨hc,h⟩ (s|b)
    · exact hc s
    cases b <;> simp only [read,weight,hw] <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]
  intro h
  refine ⟨fun s => h (.inl s),?_⟩
  have hp := h (.inr true)
  have hn := h (.inr false)
  simp only [read,weight,hw] at hp hn
  rw [abs_le]
  constructor <;> linarith

theorem read_deriv (l : Potential q O) (i : Face) {t : ℝ} {v : State} (y : State)
    (hd : HasDerivAt g v t) :
    HasDerivAt (fun u => read l i (g u - y)) (read l i v) t := by
  have h := hasDerivAt_pi.mp (hd.sub_const y)
  rcases i with s|b
  · simp only [read,expand]
    exact ((((((h 0).const_mul _).add ((h 1).const_mul _)).add ((h 2).const_mul _)).add
      ((h 3).const_mul _)).add ((h 5).const_mul _)).add ((h 7).const_mul _)
  cases b
  · exact (l.derivative _ _ t h).neg
  exact l.derivative _ _ t h


theorem decay (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (l : Potential (freeze k y hk hy.1) (k 10))
    (hc : 1024 * span l E ≤ min (y 4) (y 6))
    (hab : a ≤ b) (p : Path k m E R a b g) (hD : 0 ≤ D)
    (hw : |l.W (g a) - l.W y| ≤ span l E) (h₀ : Tube l E D y (g a)) :
    Tube l E (D * Real.exp (-(m / 256 * (b-a)))) y (g b) := by
  have ht := equilibrium_totals hm y hy.2
  have hs := span_pos l (hk 10).le hE
  have hK : k 10 ≤ (freeze k y hk hy.1).K := le_add_of_nonneg_left (hk 9).le
  rw [tube_iff] at h₀ ⊢
  refine envelope (fun i t => read l i (g t - y)) (fun i t =>
    read l i (velocity k m E R (g t))) (weight l E y) hab hD ?_ ?_ h₀ ?_ ?_
  · rintro (s|b)
    · exact (cap_bounds hE hy.1 ht s).1
    exact hs.le
  · rintro (s|b) h t ht'
    · exact trivial_cut hE hy.1 ht (p.totals t ht') h
    exact (hs.ne' h).elim
  · exact fun i t ht' => read_deriv l i y (p.deriv t ht')
  intro t ht' U hU hb i hi hact
  obtain ⟨hd,hl⟩ := (tube_iff l E U y (g t)).mpr hb
  have hn := p.nn t ht'
  have hx := p.totals t ht'
  have hp : 0 < read l i (g t - y) := hact.symm ▸ mul_pos hU hi
  rcases i with s|b'
  · have hwt : |l.W (g t) - l.W y| ≤ span l E := by
      apply (entry hk hm hE hy l ht'.1 (g := g) ⟨fun u hu => p.nn u ⟨hu.1,hu.2.trans ht'.2⟩,
        fun u hu => p.totals u ⟨hu.1,hu.2.trans ht'.2⟩,
        fun u hu => p.deriv u ⟨hu.1,hu.2.trans ht'.2⟩⟩).trans
      apply max_le le_rfl
      apply le_trans _ hw
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg hm.le (sub_nonneg.mpr ht'.1))))
    have he := exposure l (hk 10).le hK hy.1 ht hn hx hE hU.le hd hc hwt hl
    have ha := active hk hm hE hy hx hU hd (s := s) hact he
    simp only [read] at hp ⊢
    linarith only [ha,mul_pos hm hp]
  have hw' : l.W (g t - y) = l.W (g t) - l.W y := by
    simp [Potential.W,Potential.L]; ring
  have hj : span l E * U ≤ |l.W (g t) - l.W y| := by
    cases b' <;> simp only [read,weight,hw'] at hact
    · linarith only [hact,neg_le_abs (l.W (g t) - l.W y)]
    linarith only [hact,le_abs_self (l.W (g t) - l.W y)]
  have hv := restoring hk hm hy l hn hx
    (relative_window l (hk 10).le hK hy.1 ht hx hE hU.le hd) hj
  apply lt_of_mul_lt_mul_left _ hp.le
  have hneg := mul_pos hm (sq_pos_of_pos hp)
  cases b' <;> simp only [read,hw'] at hneg ⊢ <;> linarith only [hv,hneg]

end LeanTheory.CRN.Design.Critical.Tent
