/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Theory.Fields.FieldLineExistence
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Forward continuation and invariance of the nonnegative orthant -/

@[expose] public section
noncomputable section
namespace LeanTheory.Forward

open Set Filter Fields.ODEGlobal
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem compact_lip {F : E → E} (hf : ContDiff ℝ 1 F)
    {K : Set E} (hk : IsCompact K) : ∃ L, LipschitzOnWith L F K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  intro x _
  obtain ⟨L,t,ht,hl⟩ := (hf.contDiffAt (x := x)).exists_lipschitzOnWith
  exact ⟨L,t,mem_nhdsWithin_of_mem_nhds ht,hl⟩

/-- A smooth field pointing inward or tangent on each nonnegative face
preserves the orthant. Minimize the exponentially weighted coordinates
over both time and species and compare to the clipped state. -/
theorem nonnegative {n : ℕ} {F : (Fin n → ℝ) → Fin n → ℝ} (hf : ContDiff ℝ 1 F)
    (hface : ∀ x, 0 ≤ x → ∀ i, x i = 0 → 0 ≤ F x i)
    (y : ℝ → Fin n → ℝ) (h₀ : 0 ≤ y 0) (b : ℝ) (hb : 0 ≤ b)
    (hd : ∀ t ∈ Icc 0 b, HasDerivAt y (F (y t)) t) : 0 ≤ y b := by
  intro j
  change 0 ≤ y b j
  by_contra! hneg
  have cy : ContinuousOn y (Icc 0 b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  let p := fun t i => max (y t i) 0
  have cp : ContinuousOn p (Icc 0 b) := by unfold p; fun_prop
  obtain ⟨L,hL⟩ := compact_lip hf ((isCompact_Icc.image_of_continuousOn cy).union
    (isCompact_Icc.image_of_continuousOn cp))
  let a : ℝ := -(L : ℝ) - 1
  let g := fun z : ℝ × Fin n => Real.exp (a * z.1) * y z.1 z.2
  have cg : ContinuousOn g (Icc 0 b ×ˢ (univ : Set (Fin n))) := by
    have c : ContinuousOn (fun z : ℝ × Fin n => y z.1) (Icc 0 b ×ˢ univ) :=
      cy.comp continuous_fst.continuousOn (fun _ hz => hz.1)
    unfold g
    apply ContinuousOn.mul (by fun_prop)
    intro z hz
    refine ((continuous_apply z.2).continuousAt.comp_continuousWithinAt
       (c z hz)).congr_of_eventuallyEq ?_ rfl
    have hh : ∀ᶠ w : ℝ × Fin n in 𝓝 z, w.2 = z.2 :=
      continuous_snd.continuousAt.eventually (show ∀ᶠ i in 𝓝 z.2, i = z.2 by simp)
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with w hw
    simp [hw]
  obtain ⟨⟨t,i⟩,⟨ht,_⟩,hmin⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMinOn
    ⟨(b,j),⟨hb,le_rfl⟩,mem_univ _⟩ cg
  have hi : y t i < 0 := by
    have h : g (t,i) < 0 := lt_of_le_of_lt (hmin (show (b,j) ∈ Icc 0 b ×ˢ univ from
      ⟨⟨hb,le_rfl⟩,mem_univ _⟩)) (mul_neg_of_pos_of_neg (Real.exp_pos _) hneg)
    exact neg_of_mul_neg_right h (Real.exp_pos _).le
  have ht₀ : 0 < t := lt_of_le_of_ne ht.1 (by rintro rfl; exact hi.not_ge (h₀ i))
  have hn : ‖p t - y t‖ ≤ -y t i := by
    apply (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ -y t i)).mpr
    intro k
    have hle : y t i ≤ y t k := le_of_mul_le_mul_left
      (hmin (show (t,k) ∈ Icc 0 b ×ˢ univ from ⟨ht,mem_univ _⟩)) (Real.exp_pos (a*t))
    simp only [Pi.sub_apply,Real.norm_eq_abs,p]
    rw [abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _))]
    exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))
  have hface' := hface (p t) (fun k => le_max_right _ _) i (max_eq_right hi.le)
  have hle := (norm_le_pi_norm (F (p t) - F (y t)) i).trans
    ((hL.norm_sub_le (Or.inr ⟨t,ht,rfl⟩) (Or.inl ⟨t,ht,rfl⟩)).trans
      (mul_le_mul_of_nonneg_left hn L.coe_nonneg))
  rw [Pi.sub_apply,Real.norm_eq_abs] at hle
  have hpos : a * y t i + F (y t) i > 0 := by
    unfold a
    linarith [le_trans (le_abs_self _) hle]
  have dg : HasDerivAt (fun s => g (s,i)) (Real.exp (a*t) * (a*y t i + F (y t) i)) t := by
    convert (((hasDerivAt_id' t).const_mul a).exp).mul (hasDerivAt_pi.mp (hd t ht) i) using 1
    ring
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp dg).1.eventually
    (lt_mem_nhds (mul_pos (Real.exp_pos _) hpos))
  obtain ⟨s,hs',hs₀,hst⟩ := (hs.and ((eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds ht₀)).and self_mem_nhdsWithin)).exists
  rw [slope_def_field] at hs'
  exact hs'.not_ge (div_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (hmin (show (s,i) ∈ Icc 0 b ×ˢ univ from
      ⟨⟨hs₀.le,(le_of_lt hst).trans ht.2⟩,mem_univ _⟩))) (sub_nonpos.mpr (le_of_lt hst)))


/-- A compact bound valid on every finite solution from a fixed point gives
a global forward solution, unique on nonnegative times. -/
theorem continuation [ProperSpace E] {F : E → E} (hf : ContDiff ℝ 1 F)
    (x : E) (K : Set E) (hk : IsCompact K) (hx : x ∈ K)
    (hbnd : ∀ (y : ℝ → E), y 0 = x → ∀ b, 0 ≤ b →
      (∀ t ∈ Icc 0 b, HasDerivAt y (F (y t)) t) → y b ∈ K) :
    ∃ y : ℝ → E, y 0 = x ∧ (∀ t, 0 ≤ t → HasDerivAt y (F (y t)) t) ∧
      ∀ z : ℝ → E, z 0 = x → (∀ t, 0 ≤ t → HasDerivAt z (F (z t)) t) → EqOn z y (Ici 0) := by
  obtain ⟨ε,hε,loc⟩ := uniform_local_existence isOpen_univ hf.contDiffOn hk (subset_univ _)
  obtain ⟨L,hL⟩ := compact_lip hf hk
  let P := fun (b : ℝ) (y : ℝ → E) => y 0 = x ∧ ∀ t ∈ Icc 0 b, HasDerivAt y (F (y t)) t
  have eq (b : ℝ) (y z : ℝ → E) (hy : P b y) (hz : P b z) : EqOn y z (Icc 0 b) := by
    have mem (u : ℝ → E) (hu : P b u) (t : ℝ) (ht : t ∈ Ico 0 b) : u t ∈ K :=
      hbnd u hu.1 t ht.1 fun s hs => hu.2 s ⟨hs.1,hs.2.trans ht.2.le⟩
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => K)
      (fun _ _ => hL) (fun t ht => (hy.2 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hy.2 t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (mem y hy)
      (fun t ht => (hz.2 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hz.2 t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (mem z hz)
      (hy.1.trans hz.1.symm)
  have finite (n : ℕ) : ∃ y, P (n * (ε / 2)) y := by
    induction n with
    | zero =>
      obtain ⟨y,hy,hd⟩ := loc x hx 0
      refine ⟨y,hy,fun t ht => hd t ?_⟩
      simp at ht
      subst t
      constructor <;> linarith
    | succ n ih =>
      obtain ⟨y,h₀,hd⟩ := ih
      have hn : (0 : ℝ) ≤ n * (ε / 2) := by positivity
      obtain ⟨z,hz,hz'⟩ := loc _ (hbnd y h₀ _ hn hd) (n * (ε / 2))
      obtain ⟨u,hu,hu'⟩ := extend_right hε hd hz hz'
      refine ⟨u,(hu' 0 hn).trans h₀,?_⟩
      rwa [Nat.cast_succ,add_mul,one_mul]
  have all (b : ℝ) : ∃ y, P b y := by
    obtain ⟨n,hn⟩ := exists_nat_gt (b / (ε / 2))
    obtain ⟨y,hy,hd⟩ := finite n
    exact ⟨y,hy,fun t ht => hd t ⟨ht.1,ht.2.trans ((div_lt_iff₀ (by positivity)).mp hn).le⟩⟩
  choose u hu using all
  obtain ⟨v,hv,hv'⟩ := loc x hx 0
  let y := fun t => if t ≤ 0 then v t else u t t
  have agree (b t : ℝ) (ht : t ∈ Icc 0 b) : y t = u b t := by
    unfold y
    split
    · have := le_antisymm (by assumption) ht.1
      subst t
      exact hv.trans (hu b).1.symm
    · exact eq t _ _ (hu t) ⟨(hu b).1,fun r hr =>
        (hu b).2 r ⟨hr.1,hr.2.trans ht.2⟩⟩ ⟨ht.1,le_rfl⟩
  have h₀ : y 0 = x := by simp [y,hv]
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt y (F (y t)) t := by
    have hh : t < t + 1 := by linarith
    have hr : HasDerivWithinAt y (F (y t)) (Ici t) t := by
      rw [agree (t+1) t ⟨ht,hh.le⟩]
      apply ((hu (t+1)).2 t ⟨ht,hh.le⟩).hasDerivWithinAt.congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
          (gt_mem_nhds hh)] with s hs hs'
        exact agree _ s ⟨ht.trans hs,le_of_lt hs'⟩
      · exact agree _ t ⟨ht,hh.le⟩
    rcases ht.eq_or_lt with h|h
    · subst t
      have hl : HasDerivWithinAt y (F (y 0)) (Iic 0) 0 := by
        rw [h₀,← hv]
        exact (hv' 0 ⟨by linarith,by linarith⟩).hasDerivWithinAt.congr
          (fun s hs => ite_eq_left hs) (ite_eq_left le_rfl)
      simpa using hl.union hr
    · rw [agree (t+1) t ⟨ht,hh.le⟩]
      apply ((hu (t+1)).2 t ⟨ht,hh.le⟩).congr_of_eventuallyEq
      filter_upwards [Icc_mem_nhds h hh] with s hs
      exact agree _ _ hs
  exact ⟨y,h₀,hd,fun z hz hz' t ht => eq t z y ⟨hz,fun s hs => hz' s hs.1⟩
    ⟨h₀,fun s hs => hd s hs.1⟩ ⟨ht,le_rfl⟩⟩

end LeanTheory.Forward
