/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZLiftedAdjoint

/-! # Separate the ideal response from the free sensor input -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Lifted

open Phase Sensor Filters Damping Driven Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {T : Set Point} {y : State}

open Real

abbrev Pair := Point × ℝ

def idealField (k : Fin 11 → ℝ) (m E R : ℝ) (y : State) (p : Pair) : Pair :=
  (field k m E R y p.1, k 0 * obs y 6 p.1.1 - (m + k 0) * p.2)

structure Split (k : Fin 11 → ℝ) (m E R : ℝ) (y : State) (T : Set Point) (S : Set Pair) :
    Prop where
  compact : IsCompact S
  inside : ∀ p ∈ S, p.1 ∈ T
  core : Core k m E R ((fun p : Pair => p.1.1) '' S)
  lift : ∀ p ∈ S, ∃ g : ℝ → Pair, g 0 = p ∧ (∀ t, g t ∈ S) ∧
    ∀ t, HasDerivAt g (idealField k m E R y (g t)) t

variable {S : Set Pair}

theorem split_exists (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hT : Bundle k m E R y T) {p : Point} (hp : p ∈ T) :
    ∃ S, Split k m E R y T S ∧ p ∈ Prod.fst '' S := by
  obtain ⟨g,hg,hgT,hg'⟩ := hT.lift p hp
  let v := fun p : Point => k 0 * obs y 6 p.1
  have hv : Continuous v := continuous_const.mul ((Filters.cont y 6).comp continuous_fst)
  have hgc := continuous_iff_continuousAt.mpr (fun t => (hg' t).continuousAt)
  obtain ⟨C,hC⟩ := hT.compact.exists_bound_of_continuousOn hv.continuousOn
  obtain ⟨x,hx,hx'⟩ := past_filter (add_pos hm (hk 0)) (hv.comp hgc)
    (C := C) (fun t => (Real.norm_eq_abs _).symm.trans_le (hC _ (hgT t)))
  let f := fun t => (g t,x t)
  let S := closure (range f)
  have hsub : S ⊆ T ×ˢ Icc (-(C/(m+k 0))) (C/(m+k 0)) := by
    apply closure_minimal _ (hT.compact.isClosed.prod isClosed_Icc)
    rintro _ ⟨t,rfl⟩
    exact ⟨hgT t,abs_le.mp (hx t)⟩
  have hc : IsCompact S :=
    (hT.compact.prod isCompact_Icc).of_isClosed_subset isClosed_closure hsub
  have hvel : Continuous (velocity k m E R) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [velocity,envz_field,Fin.isValue] <;> fun_prop
  have hF : Continuous (idealField k m E R y) := by
    have ht := Filters.cont y 6
    unfold idealField field
    fun_prop
  have hl := complete_closure hF f (fun t => (hg' t).prodMk (hx' t)) hc
  have hf : (fun p : Pair => p.1.1) '' S ⊆ Prod.fst '' T := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨_,(hsub hw).1,rfl⟩
  refine ⟨S,⟨hc,fun _ h => (hsub h).1,⟨hc.image (continuous_fst.comp continuous_fst),
    fun z hz => hT.base.totals z (hf hz),fun z hz => hT.base.nonneg z (hf hz),?_⟩,hl⟩,
    f 0,subset_closure (mem_range_self _),hg⟩
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨l,hl₀,hlT,hd⟩ := hl w hw
  exact ⟨fun t => (l t).1.1,congrArg (fun p : Pair => p.1.1) hl₀,
    fun t => ⟨_,hlT t,rfl⟩,fun t => (hd t).fst.fst⟩

theorem ideal_stock (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hT : Bundle k m E R y T) (hS : Split k m E R y T S)
    {M : Row → ℝ} (h : ∀ i, Peak T (row k 0 y i) (M i)) {p : Pair} (hp : p ∈ S) :
    (m + k 0) * |p.2| ≤ 2 * k 0 * M 5 ∧
    |p.2 + p.1.2| ≤ (1 + 2 * exp (-2)) * M 5 := by
  obtain ⟨g,hg,hc,hd⟩ := hS.lift p hp
  let G := fun t => row k 0 y 5 (g t).1
  let e := fun t => (g t).1.2
  let X := fun t => (g t).2
  have hG (t) : |G t| ≤ M 5 := (h 5).bound _ (hS.inside _ (hc t))
  have he (t) : |e t| ≤ M 5 :=
    (filter_bound hk hm hT h _ (hS.inside _ (hc t))).trans (filter_le hk hm (h 5).pos)
  have heq (t) : G t - e t = obs y 6 (g t).1.1 := by
    norm_num [G,e,row,weight,value,changeRows]
  have hdX (t) : HasDerivAt X (k 0 * (G t - e t) - (m + k 0) * X t) t := by
    rw [heq]
    exact (hd t).snd
  have hde (t) : HasDerivAt e (k 10 * (G t - e t) - m * e t) t := by
    rw [heq]
    exact (hd t).fst.snd
  obtain ⟨B,hB⟩ := hS.compact.exists_bound_of_continuousOn continuous_snd.continuousOn
  have hb (t) : |X t| ≤ B := (Real.norm_eq_abs _).symm.trans_le (hB _ (hc t))
  rw [← hg]
  refine ⟨?_,response_bound (hk 0) (hk 10) hm (h 5).pos hG hb he hdX hde⟩
  apply past_abs (u := fun t => k 0 * (G t - e t)) (add_pos hm (hk 0)) hb _ hdX 0
  intro t
  rw [abs_mul,abs_of_pos (hk 0)]
  linarith only [mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add (hG t) (he t))) (hk 0).le]

def residual (y : State) (p : Pair) := obs y 0 p.1.1 - p.2

theorem residual_cont (y : State) : Continuous (residual y) :=
  ((Filters.cont y 0).comp (continuous_fst.comp continuous_fst)).sub continuous_snd


theorem residual_rows (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    (hS : Split k m E R y T S) {M : Row → ℝ} (h : ∀ i, Peak T (row k 0 y i) (M i))
    (hq : m * M 5 ≤ 2 * productive k * M 5) {p : Pair} (hp : p ∈ S) :
    m * |residual y p| ≤ 4 * k 1 * M 5 := by
  let c := 2 * productive k * M 5 / m
  have hc : m * c = 2 * productive k * M 5 := mul_div_cancel₀ _ hm.ne'
  have hc' : M 5 ≤ c := le_of_mul_le_mul_left (hq.trans_eq hc.symm) hm
  have hz := (unshifted hk hm hy hT h hc' hc.ge).2.1
  have hZ (w) (hw : w ∈ S) : |row k 0 y 1 w.1| ≤ c :=
    ((h 1).bound _ (hS.inside w hw)).trans hz
  let f := fun w : Pair => row k 0 y 0 w.1 + Sensor.ratio k * w.2
  have hf : Continuous f := ((row_cont k 0 y 0).comp continuous_fst).add
    (continuous_const.mul continuous_snd)
  obtain ⟨L,hL⟩ := peak hS.compact ⟨p,hp⟩ hf.continuousOn
  have hl : L ≤ c := by
    obtain ⟨w,hw,he⟩ := hL.attained
    obtain ⟨g,hg,hcS,hd⟩ := hS.lift w hw
    have ht := hd 0
    rw [hg] at ht
    have hd₁ : HasDerivAt (fun t => (g t).1) (field k m E R y w.1) 0 := ht.fst
    have hd₂ : HasDerivAt (fun t => (g t).2)
        (k 0 * obs y 6 w.1.1 - (m + k 0) * w.2) 0 := ht.snd
    let D := fun z : Pair => k 0 * row k 0 y 1 z.1 - (m + k 0) * f z
    have hdf : HasDerivAt (fun t => f (g t)) (D w) 0 := by
      have hd₀ := row_deriv hk hm hy hT (hS.inside _ hw) hd₁ 0 0
      convert hd₀.add (hd₂.const_mul (Sensor.ratio k)) using 1
      norm_num [D,f,motion,row,weight,value,changeRows]
      ring
    have hd' := stationary (u := f) (du := D) hw
      (fun z hz => (hL.bound z hz).trans he.ge) g hg hcS hdf
    have hid : (m + k 0) * f w = k 0 * row k 0 y 1 w.1 := (sub_eq_zero.mp hd').symm
    have ha := congrArg abs hid
    rw [abs_mul,abs_of_pos (add_pos hm (hk 0)),he,abs_mul,abs_of_pos (hk 0)] at ha
    apply le_of_mul_le_mul_left _ (hk 0)
    linarith only [ha,mul_nonneg hm.le hL.pos,mul_le_mul_of_nonneg_left (hZ w hw) (hk 0).le]
  have hα : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
    (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
  have hid : Sensor.ratio k * residual y p = row k 0 y 1 p.1 - f p := by
    norm_num [residual,f,row,weight,value,changeRows]
    ring
  have ht := (abs_sub _ _).trans (add_le_add (hZ p hp) ((hL.bound p hp).trans hl))
  rw [← hid,abs_mul,abs_of_pos hα] at ht
  apply le_of_mul_le_mul_left _ hα
  rw [← Driven.supply hk] at hc
  linarith only [hc,mul_le_mul_of_nonneg_left ht hm.le]

end LeanTheory.CRN.Design.Critical.Lifted
