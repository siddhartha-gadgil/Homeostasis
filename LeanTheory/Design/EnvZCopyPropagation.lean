/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZCopyDeficit

/-! # Uniform propagation of deficits in the centered coordinates -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy.Center

open Phase Sensor Filter Set

variable {k : Fin 11 → ℝ} {θ ε δ : ℝ} {S : Set State} {f d : State → Rows}

/-- The five rows with bounded transition rates. The last row is only
required to stay bounded, irrespective of the speed of transfer. -/
structure Box (k : Fin 11 → ℝ) (θ ε : ℝ) (S : Set State) (f d : State → Rows) : Prop where
  low : 0 ≤ θ
  high : θ ≤ 1
  error : 0 ≤ ε
  compact : IsCompact S
  cont : ∀ i, Continuous (fun x => f x i)
  path : ∀ x ∈ S, ∃ g : ℝ → State, g 0 = x ∧ (∀ t, g t ∈ S) ∧
    ∀ i, HasDerivAt (fun t => f (g t) i) (d x i) 0
  bound : ∀ x ∈ S, ∀ i, 0 ≤ f x i ∧ f x i ≤ 2
  approx : ∀ x ∈ S, ∀ i, i ≠ 5 → |d x i - field k θ 0 0 (f x) i| ≤ ε

theorem Box.pair (p : Box k θ ε S f d) (i j : Row) :
    Pair S (fun x => f x i) (fun x => f x j) (fun x => d x i) (fun x => d x j) := by
  refine ⟨p.compact,(p.cont i).continuousOn,(p.cont j).continuousOn,?_⟩
  intro x hx
  obtain ⟨g,hg,hc,hd⟩ := p.path x hx
  exact ⟨g,hg,hc,hd i,hd j⟩

private theorem small_power (n : ℕ) {L P : ℝ} (hl : 0 < L) (hp : 0 < P)
    (hδ : 0 < δ) : ∃ r : ℝ, 0 < r ∧ ∀ u v e : ℝ, v ≤ r → e ≤ r →
    u ^ n ≤ L * v + P * e → u < δ := by
  let r := δ ^ n / (L + P) / 2
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r,hr,?_⟩
  intro u v e hv he hu
  have h : r < δ ^ n / (L + P) := by unfold r at *; linarith only [hr]
  rw [lt_div_iff₀ (by positivity)] at h
  by_contra! hh
  linarith only [h,pow_le_pow_left₀ hδ.le hh n,hu,mul_le_mul_of_nonneg_left hv hl.le,
    mul_le_mul_of_nonneg_left he hp.le]

theorem edge {C J a : ℝ} (hc : 0 < C) (hj : 0 < J) (ha : 0 < a) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ {k θ ε S f d}, Box k θ ε S f d → ε ≤ r → ∀ i j : Row,
      (∀ x ∈ S, d x i ≤ C) → (∀ x ∈ S, a * f x i - J * f x j - ε ≤ d x j) →
      ∀ x ∈ S, f x j ≤ r → f x i < δ := by
  let L := (2 * C + J * 2 + 1) / a
  have hl : 0 < L := by unfold L; positivity
  obtain ⟨r,hr,h⟩ := small_power 2 hl (show 0 < 2 * L by positivity) hδ
  refine ⟨r,hr,?_⟩
  intro k θ ε S f d p he i j h₁ h₂ x hx hv
  exact h _ _ _ hv he ((p.pair i j).upstream (by norm_num) hl hj.le p.error
    (div_mul_cancel₀ _ ha.ne').ge (fun z hz => p.bound z hz i)
    (fun z hz => (p.bound z hz j).1) h₁ h₂ x hx)

def Weights.sum (w : Weights k) := 1 + w.b + w.c + w.d
def Weights.read (w : Weights k) (X : Rows) := X 1 + w.b * X 2 + w.c * X 3 + w.d * X 4

theorem Box.aggregate (p : Box k θ ε S f d) (w : Weights k) :
    Pair S (fun x => w.read (f x)) (fun x => f x 0) (fun x => w.read (d x))
      (fun x => d x 0) := by
  refine ⟨p.compact,?_,(p.cont 0).continuousOn,?_⟩
  · have h := p.cont
    unfold Weights.read
    exact (show Continuous _ by fun_prop).continuousOn
  intro x hx
  obtain ⟨g,hg,hc,hd⟩ := p.path x hx
  exact ⟨g,hg,hc,(((hd 1).add ((hd 2).const_mul _)).add ((hd 3).const_mul _)).add
    ((hd 4).const_mul _),hd 0⟩

theorem Box.drain (p : Box k θ ε S f d) (hk : ∀ i, 0 < k i) (w : Weights k)
    (x) (hx : x ∈ S) :
    w.read (d x) ≤ -(k 1 * ratio k / 8 / w.sum) * w.read (f x) +
      k 1 * ratio k * f x 0 + w.sum * ε := by
  have h (i) (hi : i ≠ 5) := (abs_le.mp (p.approx x hx i hi)).2
  have h₁ := h 1 (by norm_num)
  have h₂ := h 2 (by norm_num)
  have h₃ := h 3 (by norm_num)
  have h₄ := h 4 (by norm_num)
  norm_num [field] at h₁ h₂ h₃ h₄
  obtain ⟨hb,hc,hd⟩ := w.pos
  have hn (i) := (p.bound x hx i).1
  have hr := w.drain hk (q := f x 0) p.high (hn 1) (hn 2) (hn 3) (hn 4)
  unfold Weights.read Weights.sum
  linarith only [hr,h₁,mul_le_mul_of_nonneg_left h₂ hb.le,mul_le_mul_of_nonneg_left h₃ hc.le,
    mul_le_mul_of_nonneg_left h₄ hd.le]


theorem follow_input (hk : ∀ i, 0 < k i) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ {θ ε S f d}, Box k θ ε S f d → ε ≤ r →
      ∀ x ∈ S, f x 0 ≤ r → f x 4 < δ := by
  let w := weights hk
  obtain ⟨hb,hc,hd⟩ := w.pos
  have hw : 1 ≤ w.sum := by unfold Weights.sum; linarith
  have hs := zero_lt_one.trans_le hw
  have hC := mul_pos (hk 1) (coeff hk).1
  let a := k 1 * ratio k / 8 / w.sum
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt ((k 7 + 2) / a)
  rw [div_lt_iff₀ ha] at hn
  let M := 2 * w.sum
  have hm : 0 < M := by unfold M; positivity
  let L := (n + 1 : ℝ) * M ^ n * (k 1 * ratio k)
  have hl : 0 < L := by unfold L; positivity
  obtain ⟨r,hr,h⟩ := small_power (n + 1) hl
    (show 0 < ((n + 1 : ℝ) * M ^ n + L) * w.sum by positivity) (mul_pos hd hδ)
  refine ⟨r,hr,?_⟩
  intro θ ε S f d p he x hx hq
  have bounds (z) (hz : z ∈ S) : 0 ≤ w.read (f z) ∧ w.read (f z) ≤ M := by
    have hu := p.bound z hz
    unfold Weights.read M Weights.sum
    constructor
    · exact add_nonneg (add_nonneg (add_nonneg (hu 1).1
        (mul_nonneg hb.le (hu 2).1)) (mul_nonneg hc.le (hu 3).1)) (mul_nonneg hd.le (hu 4).1)
    linarith only [(hu 1).2,mul_le_mul_of_nonneg_left (hu 2).2 hb.le,
      mul_le_mul_of_nonneg_left (hu 3).2 hc.le,mul_le_mul_of_nonneg_left (hu 4).2 hd.le]
  have input (z) (hz : z ∈ S) : -k 7 * f z 0 - w.sum * ε ≤ d z 0 := by
    have h₀ := (abs_le.mp (p.approx z hz 0 (by norm_num))).1
    norm_num [field] at h₀
    linarith only [h₀,mul_nonneg (hk 7).le (p.bound z hz 5).1,
      mul_le_mul_of_nonneg_right hw p.error]
  have h₀ := (p.aggregate w).downstream n hl hC.le (mul_nonneg hs.le p.error)
    (a := a) (by linarith only [ha,hn]) le_rfl bounds (fun z hz => (p.bound z hz 0).1)
    (p.drain hk w) input (hk 7).le x hx
  rw [← mul_assoc _ w.sum ε] at h₀
  have h₁ := h _ _ _ hq he h₀
  unfold Weights.read at h₁
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [h₁,(p.bound x hx 1).1,mul_nonneg hb.le (p.bound x hx 2).1,
    mul_nonneg hc.le (p.bound x hx 3).1]

def loadZ (k : Fin 11 → ℝ) := k 1 + k 2 * τ k + k 1 * ratio k

theorem upstream (hk : ∀ i, 0 < k i) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ {θ ε S f d}, Box k θ ε S f d → ε ≤ r →
      ∀ x ∈ S, (f x 1 ≤ r ∨ f x 2 ≤ r) → f x 0 < δ := by
  obtain ⟨ha,ht,_⟩ := coeff hk
  have hj := hk 7
  have hz : 0 < loadZ k := add_pos (add_pos (hk 1) (mul_pos (hk 2) ht))
    (mul_pos (hk 1) ha)
  obtain ⟨r,hr,h⟩ := edge (show 0 < k 7 * 2 + 1 by positivity) hz (mul_pos (hk 1) ha) hδ
  obtain ⟨s,hs,h'⟩ := edge (show 0 < loadZ k * 2 + 1 by positivity)
    (add_pos (hk 0) (mul_pos (hk 8) (Growth.Y_pos hk))) (hk 0) hr
  refine ⟨min 1 (min r s),by positivity,?_⟩
  intro θ ε S f d p he x hx h₂
  obtain ⟨he₁,he₂⟩ := le_min_iff.mp he
  have he₃ := le_min_iff.mp he₂
  have hz' (u) (hu : u ∈ S) := abs_le.mp (p.approx u hu 1 (by norm_num))
  have hv := mul_pos (hk 2) ht
  have hw := mul_pos (hk 1) ha
  apply h p he₃.1 0 1 _ _ x hx
  · rcases h₂ with h₂|h₂
    · exact h₂.trans ((min_le_right _ _).trans (min_le_left _ _))
    apply (h' p he₃.2 1 2 _ _ x hx (h₂.trans ((min_le_right _ _).trans
      (min_le_right _ _)))).le
    · intro u hu
      have hu' := (hz' u hu).2
      norm_num [field] at hu'
      unfold loadZ at hz ⊢
      have hb := p.bound u hu
      linarith only [hu',he₁,mul_le_mul_of_nonneg_left (hb 2).2 (hk 1).le,
        mul_le_mul_of_nonneg_left (hb 3).2 hv.le,mul_le_mul_of_nonneg_left (hb 0).2 hw.le,
        mul_nonneg hz.le (hb 1).1]
    · intro u hu
      have hu' := (abs_le.mp (p.approx u hu 2 (by norm_num))).1
      norm_num [field] at hu'
      have hp := (mul_pos (hk 8) (Growth.Y_pos hk)).le
      linarith only [hu',mul_nonneg hp (p.bound u hu 4).1,
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (p.bound u hu 2).1 p.high) hp]
  · intro u hu
    have hu' := (abs_le.mp (p.approx u hu 0 (by norm_num))).2
    norm_num [field] at hu'
    linarith only [hu',he₁,mul_nonneg hj.le (p.bound u hu 0).1,
      mul_le_mul_of_nonneg_left (p.bound u hu 5).2 hj.le]
  intro u hu
  have hu' := (hz' u hu).1
  norm_num [field] at hu'
  unfold loadZ
  linarith only [hu',mul_nonneg (hk 1).le (p.bound u hu 2).1,mul_nonneg hv.le (p.bound u hu 3).1]


/-- At a positive extremum of the signed rows the ordinary copying terms
must be small. The final row has an additional nonnegative input. -/
def Peak (k : Fin 11 → ℝ) (θ ε : ℝ) (X : Rows) :=
  ∃ i, X i = 0 ∧ field k θ 0 0 X i ≤ ε

theorem peak_input (hk : ∀ i, 0 < k i) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ {θ ε S f d}, Box k θ ε S f d → 0 < θ → ε ≤ r * θ →
      ∀ x ∈ S, Peak k θ ε (f x) → f x 0 < δ := by
  obtain ⟨s,hs,h⟩ := upstream hk hδ
  have hD := add_pos (hk 3) (hk 4)
  have hK := add_pos (hk 9) (hk 10)
  have hI := hk 6
  refine ⟨min s (min ((k 3 + k 4) * s) (min ((k 9 + k 10) * s) (k 6 * δ / 2))),
    by positivity,?_⟩
  intro θ ε S f d p ht he x hx hp
  have he' := he.trans (mul_le_of_le_one_right (by positivity) p.high)
  obtain ⟨he₁,he₂⟩ := le_min_iff.mp he'
  obtain ⟨he₃,he₄⟩ := le_min_iff.mp he₂
  obtain ⟨_,he₆⟩ := le_min_iff.mp he₄
  have hh := h p he₁ x hx
  obtain ⟨i,hi,hf⟩ := hp
  fin_cases i <;> norm_num [field] at hi hf
  · rwa [hi]
  · exact hh (.inl (hi.le.trans hs.le))
  · exact hh (.inr (hi.le.trans hs.le))
  · apply hh
    left
    rw [hi,sub_zero] at hf
    exact le_of_mul_le_mul_left (hf.trans he₃) hD
  · apply hh
    right
    apply le_of_mul_le_mul_left _ (mul_pos hK ht)
    have heK : ε ≤ (k 9 + k 10) * s * θ := he.trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) ht.le)
    linarith only [hf,heK,
      congrArg (fun z => (k 9 + k 10) * z) hi]
  · rw [hi,sub_zero] at hf
    exact lt_of_mul_lt_mul_left (hf.trans_lt (he₆.trans_lt (half_lt_self
      (mul_pos hI hδ)))) hI.le

def signal (k : Fin 11 → ℝ) (θ : ℝ) (X : Rows) :=
  β k * (1 - X 0) - θ * (1 - X 2) + (1 - β k) * (θ - X 4)

/-- The output displacement has the restoring sign, uniformly on compact
subintervals of the subthreshold output range. -/
theorem peak_sign (hk : ∀ i, 0 < k i) {l : ℝ} (hl : 0 < l) :
    ∃ r : ℝ, 0 < r ∧ ∀ {θ ε S f d}, Box k θ ε S f d → 0 < θ → θ ≤ 1 - l →
      ε ≤ r * θ → ∀ x ∈ S, Peak k θ ε (f x) → 0 < signal k θ (f x) := by
  have hb := (coeff hk).2.2.1
  have hb' : β k ≤ 1 := by
    rw [β,div_le_iff₀ (add_pos (hk 9) (hk 10))]
    linarith [hk 9]
  have hδ : 0 < β k * l := mul_pos hb hl
  obtain ⟨s,hs,h⟩ := follow_input hk hδ
  obtain ⟨r,hr,hp⟩ := peak_input hk (lt_min hs hδ)
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro θ ε S f d p ht hu he x hx hpeak
  have he₁ := he.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le)
  have he₂ := (he.trans (mul_le_of_le_one_right (lt_min hr hs).le p.high)).trans (min_le_right _ _)
  obtain ⟨hq,hq'⟩ := lt_min_iff.mp (hp p ht he₁ x hx hpeak)
  have hh := h p he₂ x hx hq.le
  unfold signal
  linarith only [mul_lt_mul_of_pos_left hq' hb,mul_le_mul_of_nonneg_left hh.le
    (sub_nonneg.mpr hb'),mul_le_mul_of_nonneg_left hu hb.le,
    mul_nonneg p.low (p.bound x hx 2).1]

end LeanTheory.CRN.Design.Critical.Copy.Center
