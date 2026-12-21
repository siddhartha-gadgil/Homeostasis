/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZCuts

/-! # Concave bounds with a corner at every equilibrium subset mass -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Tent

open Filter Set

variable {ι : Type*} [Fintype ι] {E : ℝ}

/-- One supporting tent at mass p. -/
def piece (E p t : ℝ) := min ((E-p)*t) (p*(E-t))

def slope (E p t : ℝ) := if (E-p)*t ≤ p*(E-t) then E-p else -p

theorem support (E p t u : ℝ) :
    piece E p u ≤ piece E p t + slope E p t * (u-t) := by
  unfold slope piece
  split
  · rename_i h
    rw [min_eq_left h]
    exact (min_le_left _ _).trans_eq (by ring)
  rename_i h
  rw [min_eq_right (le_of_not_ge h)]
  exact (min_le_right _ _).trans_eq (by ring)

theorem corner (E t u : ℝ) :
    piece E t u ≤ piece E t t + (E/2-t) * (u-t) - E/2 * |u-t| := by
  have he : piece E t t = (E-t)*t := min_eq_left (le_of_eq (mul_comm _ _))
  rw [he]
  rcases le_total u t with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    exact (min_le_left _ _).trans_eq (by ring)
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  exact (min_le_right _ _).trans_eq (by ring)

def width (E : ℝ) (p : ι → ℝ) (t : ℝ) := ∑ i, piece E (p i) t

theorem pointed (E : ℝ) (p : ι → ℝ) (i : ι) :
    ∃ a : ℝ, ∀ u : ℝ, width E p u ≤ width E p (p i) + a * (u - p i) -
      E / 2 * |u - p i| := by
  classical
  let s := Finset.univ.erase i
  refine ⟨(∑ j ∈ s, slope E (p j) (p i)) + (E/2 - p i),?_⟩
  intro u
  have hs := Finset.sum_le_sum (s := s) (fun j _ => support E (p j) (p i) u)
  rw [Finset.sum_add_distrib,← Finset.sum_mul] at hs
  have he (t) : width E p t = (∑ j ∈ s, piece E (p j) t) + piece E (p i) t :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  rw [he,he]
  linarith only [hs,corner E (p i) u]

theorem bounds (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ E)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ E) :
    0 ≤ width E p t ∧ width E p t ≤ Fintype.card ι * (t * (E - t)) := by
  constructor
  · apply Finset.sum_nonneg
    intro i _
    exact le_min (mul_nonneg (sub_nonneg.mpr (hp i).2) ht)
      (mul_nonneg (hp i).1 (sub_nonneg.mpr hu))
  have h (i) : piece E (p i) t ≤ t * (E-t) := by
    rcases le_total (p i) t with hl|hl
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hu))
    rw [mul_comm t]
    exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hl _) ht)
  simpa [width] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)



def mass (w : ι → ℝ) (s : Finset ι) := ∑ i ∈ s, w i

/-- At a maximizing cut, normalized deviations on opposite sides of the
cut are separated by a common interval, independent of the weights. -/
theorem separation {w d : ι → ℝ} {c : ℝ} (hw : ∀ i, 0 < w i) (hc : 0 ≤ c)
    (s : Finset ι)
    (h : ∀ t : Finset ι, mass d t - c * width E (mass w) (mass w t) ≤
      mass d s - c * width E (mass w) (mass w s)) :
    ∃ a : ℝ, (∀ i ∈ s, (a + c * E / 2) * w i ≤ d i) ∧
      (∀ i ∉ s, d i ≤ (a - c * E / 2) * w i) := by
  classical
  obtain ⟨a,ha⟩ := pointed E (mass w) s
  refine ⟨c * a,?_,?_⟩
  · intro i hi
    have he (f : ι → ℝ) : mass f (s.erase i) = mass f s - f i :=
      eq_sub_of_add_eq (Finset.sum_erase_add s f hi)
    have hu := ha (mass w (s.erase i))
    have ht := h (s.erase i)
    rw [he,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos (hw i)] at hu
    rw [he,he] at ht
    linarith only [ht,mul_le_mul_of_nonneg_left hu hc]
  intro i hi
  have he (f : ι → ℝ) : mass f (insert i s) = f i + mass f s := Finset.sum_insert hi
  have hu := ha (mass w (insert i s))
  have ht := h (insert i s)
  rw [he,add_sub_cancel_right,abs_of_pos (hw i)] at hu
  rw [he,he] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left hu hc]


theorem mass_range {w : ι → ℝ} (hw : ∀ i, 0 < w i) (he : mass w Finset.univ = E)
    (s : Finset ι) : 0 ≤ mass w s ∧ mass w s ≤ E := by
  refine ⟨Finset.sum_nonneg (fun i _ => (hw i).le),?_⟩
  rw [← he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => (hw i).le)

variable {α : Type*} [TopologicalSpace α] {S : Set α} {d v : α → ι → ℝ} {w : ι → ℝ}

/-- An abstract cut test. At a stationary positive cut, strict separation
with half-gap δ must be impossible. The resulting comparison uses no lower
bound on equilibrium proportions or individual transition rates. -/
theorem comparison (hE : 0 < E) (hw : ∀ i, 0 < w i) (he : mass w Finset.univ = E)
    {δ : ℝ} (hδ : 0 ≤ δ) (hc : IsCompact S)
    (hd : ∀ s, ContinuousOn (fun x => mass (d x) s) S)
    (hp : ∀ x ∈ S, ∀ s, ∃ g : ℝ → α, g 0 = x ∧ (∀ t, g t ∈ S) ∧
      HasDerivAt (fun t => mass (d (g t)) s) (mass (v x) s) 0)
    (hn : ∀ x ∈ S, ∀ s, 0 < mass (d x) s → mass (v x) s = 0 → ∀ a : ℝ,
      (∀ i ∈ s, (a + δ) * w i < d x i) →
      (∀ i ∉ s, d x i < (a - δ) * w i) → False)
    (x : α) (hx : x ∈ S) (s : Finset ι) :
    mass (d x) s ≤ 2 * δ / E * width E (mass w) (mass w s) := by
  classical
  let W := fun t => width E (mass w) (mass w t)
  have hw' (t) : 0 ≤ W t :=
    (bounds (mass w) (mass_range hw he) (mass_range hw he t).1 (mass_range hw he t).2).1
  by_contra! h
  have hu : ∃ c : ℝ, 2 * δ / E < c ∧ c * W s < mass (d x) s := by
    rcases (hw' s).eq_or_lt with hs|hs
    · change 2 * δ / E * W s < _ at h
      rw [← hs,mul_zero] at h
      exact ⟨2 * δ / E + 1,by linarith,by rwa [← hs,mul_zero]⟩
    obtain ⟨c,h₁,h₂⟩ := exists_between ((lt_div_iff₀ hs).mpr h)
    exact ⟨c,h₁,(lt_div_iff₀ hs).mp h₂⟩
  obtain ⟨c,h₁,h₂⟩ := hu
  have hpos : 0 < c := lt_of_le_of_lt (by positivity) h₁
  rw [div_lt_iff₀ hE] at h₁
  let F := fun t z => mass (d z) t - c * W t
  have aux (t) := hc.exists_isMaxOn ⟨x,hx⟩ (f := F t) ((hd t).sub continuousOn_const)
  choose z hz hmax using aux
  obtain ⟨t,ht⟩ := Finite.exists_max (fun t => F t (z t))
  have hb (u) (y) (hy : y ∈ S) : F u y ≤ F t (z t) := (hmax u hy).trans (ht u)
  have hm : 0 < mass (d (z t)) t := by
    have h' := hb s x hx
    unfold F at h'
    linarith only [h',h₂,mul_nonneg hpos.le (hw' t)]
  obtain ⟨g,hg,hcl,dg⟩ := hp (z t) (hz t) t
  have hloc : IsLocalMax (fun l => mass (d (g l)) t) 0 := by
    apply Filter.Eventually.of_forall
    intro l
    dsimp only
    rw [hg]
    exact (sub_le_sub_iff_right (c * W t)).mp (hb t _ (hcl l))
  obtain ⟨a,ha,hb'⟩ := separation (E := E) (d := d (z t)) hw hpos.le t
    (fun u => hb u _ (hz t))
  apply hn _ (hz t) t hm (hloc.hasDerivAt_eq_zero dg) a
  · intro i hi
    exact (mul_lt_mul_of_pos_right (by linarith only [h₁]) (hw i)).trans_le (ha i hi)
  intro i hi
  exact (hb' i hi).trans_lt (mul_lt_mul_of_pos_right (by linarith only [h₁]) (hw i))

end LeanTheory.CRN.Design.Critical.Tent
