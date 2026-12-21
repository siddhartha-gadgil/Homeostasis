/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenTightFamily

/-! # Cumulative occupation before return to ADP-bound sensor -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven.Passage

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {r s d e : ℝ} {x f : State}

/-- The expected occupations in the open sensor chain, with free regulator
held fixed. The proof uses only their four balance equations. -/
def Z (k : Fin 11 → ℝ) (x : State) := (x 1 + x 2 + x 3 + x 5) / k 1

def T (k : Fin 11 → ℝ) (x : State) := (x 2 + k 2 * Z k x) / (k 3 + k 4)

def C (k : Fin 11 → ℝ) (x : State) := (x 3 + x 5 + k 4 * T k x) / k 7

def P (k : Fin 11 → ℝ) (r : ℝ) (x : State) :=
  (x 3 + k 4 * T k x + k 6 * C k x) / (k 5 * r)

theorem rows (hk : ∀ i, 0 < k i) (hr : 0 < r) (x : State) :
    k 1 * Z k x = x 1 + x 2 + x 3 + x 5 ∧
    (k 3 + k 4) * T k x = x 2 + k 2 * Z k x ∧
    k 7 * C k x = x 3 + x 5 + k 4 * T k x ∧
    k 5 * r * P k r x = x 3 + k 4 * T k x + k 6 * C k x :=
  ⟨mul_div_cancel₀ _ (hk 1).ne',mul_div_cancel₀ _ (add_pos (hk 3) (hk 4)).ne',
    mul_div_cancel₀ _ (hk 7).ne',mul_div_cancel₀ _ (mul_pos (hk 5) hr).ne'⟩

/-- The effect of a one-sided input at the donor can be measured by
charging it only to that state. -/
theorem dissipation (hk : ∀ i, 0 < k i) (hr : 0 < r)
    (hz : f 1 + (k 1 + k 2 + m) * x 1 ≤ k 3 * x 2 + k 7 * x 5)
    (ht : f 2 + (k 3 + k 4 + m) * x 2 = k 2 * x 1)
    (hu : f 3 + f 5 + m * (x 3 + x 5) ≤ k 4 * x 2 - k 7 * x 5)
    (hp : f 3 + (k 5 * r + m) * x 3 ≤ k 4 * x 2 + k 6 * x 5) :
    Z k f + m * Z k x + x 1 ≤ 0 ∧ T k f + m * T k x + x 2 ≤ 0 ∧
    C k f + m * C k x + x 5 ≤ 0 ∧ P k r f + m * P k r x + x 3 ≤ 0 := by
  obtain ⟨a,b,c,d⟩ := rows hk hr x
  obtain ⟨a',b',c',d'⟩ := rows hk hr f
  have h₁ : Z k f + m * Z k x + x 1 ≤ 0 := by
    apply le_of_mul_le_mul_left _ (hk 1)
    linarith only [a',congrArg (fun u => m * u) a,hz,ht,hu]
  have h₂ : T k f + m * T k x + x 2 ≤ 0 := by
    apply le_of_mul_le_mul_left _ (add_pos (hk 3) (hk 4))
    linarith only [b',congrArg (fun u => m * u) b,ht,mul_le_mul_of_nonneg_left h₁ (hk 2).le]
  have h₅ : C k f + m * C k x + x 5 ≤ 0 := by
    apply le_of_mul_le_mul_left _ (hk 7)
    linarith only [c',congrArg (fun u => m * u) c,hu,mul_le_mul_of_nonneg_left h₂ (hk 4).le]
  refine ⟨h₁,h₂,h₅,?_⟩
  apply le_of_mul_le_mul_left _ (mul_pos (hk 5) hr)
  linarith only [d',congrArg (fun u => m * u) d,hp,mul_le_mul_of_nonneg_left h₂ (hk 4).le,
    mul_le_mul_of_nonneg_left h₅ (hk 6).le]

/-- The shifted donor is the only nonzero component of the correction. -/
def shift (y : State) (s d e : ℝ) (x : State) : State :=
  fun i => s * (x i - y i) - d * y i - if i = 3 then e else 0

theorem shifted (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hd : 0 ≤ d) (he : 0 ≤ e)
    (ha : s * (x 0 - y 0) ≤ d * y 0)
    (hb : -(e * y 4) ≤ s * (x 3 * (x 4 - y 4))) :
    let u := shift y s d e x
    let v := s • velocity k m E R x
    Z k v + m * Z k u + u 1 ≤ 0 ∧ T k v + m * T k u + u 2 ≤ 0 ∧
    C k v + m * C k u + u 5 ≤ 0 ∧ P k (y 4) v + m * P k (y 4) u + u 3 ≤ 0 := by
  have h₀ := hy.2 0
  have h₁ := hy.2 1
  have h₂ := hy.2 2
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  have h₇ := hy.2 7
  norm_num [envz_field] at h₀ h₁ h₂ h₃ h₅ h₇
  have hE : 0 < E := by
    have ht : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
      congrFun (equilibrium_totals hm y hy.2) 0
    linarith only [ht,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  intro u v
  apply dissipation hk (hy.1 4)
  all_goals norm_num [u,v,shift,velocity,envz_field]
  · linarith only [congrArg (fun t => (s+d) * t) h₁,mul_le_mul_of_nonneg_left ha (hk 0).le,
      mul_nonneg hd (mul_pos hm hE).le]
  · linarith only [congrArg (fun t => (s+d) * t) h₂]
  · linarith only [congrArg (fun t => (s+d) * t) h₃,congrArg (fun t => (s+d) * t) h₅,
      mul_nonneg hm.le he]
  linarith only [congrArg (fun t => (s+d) * t) h₃,mul_le_mul_of_nonneg_left hb (hk 5).le,
    mul_nonneg hm.le he]


/-- A scalar observable for which differentiation commutes with evaluation. -/
structure Row (L : State → ℝ) : Prop where
  cont : Continuous L
  diff : ∀ (g : ℝ → State) (v : State), HasDerivAt g v 0 →
    HasDerivAt (fun t => L (g t)) (L v) 0

theorem linear (k : Fin 11 → ℝ) (r : ℝ) :
    Row (Z k) ∧ Row (T k) ∧ Row (C k) ∧ Row (P k r) := by
  have hZ : Row (Z k) := by
    refine ⟨by unfold Z; fun_prop,?_⟩
    intro g v h
    have h' := hasDerivAt_pi.mp h
    exact ((((h' 1).add (h' 2)).add (h' 3)).add (h' 5)).div_const (k 1)
  have hT : Row (T k) := by
    refine ⟨by unfold T Z; fun_prop,?_⟩
    intro g v h
    exact ((hasDerivAt_pi.mp h 2).add ((hZ.diff g v h).const_mul (k 2))).div_const (k 3 + k 4)
  have hC : Row (C k) := by
    refine ⟨by unfold C T Z; fun_prop,?_⟩
    intro g v h
    have h' := hasDerivAt_pi.mp h
    exact (((h' 3).add (h' 5)).add ((hT.diff g v h).const_mul (k 4))).div_const (k 7)
  refine ⟨hZ,hT,hC,by unfold P C T Z; fun_prop,?_⟩
  intro g v h
  exact (((hasDerivAt_pi.mp h 3).add ((hT.diff g v h).const_mul (k 4))).add
    ((hC.diff g v h).const_mul (k 6))).div_const (k 5 * r)

theorem Row.maximum {L : State → ℝ} (hl : Row L) (hS : Core k m E R S)
    (hne : S.Nonempty) (y : State) (s d e : ℝ) :
    ∃ z ∈ S, (∀ x ∈ S, L (shift y s d e x) ≤ L (shift y s d e z)) ∧
      L (s • velocity k m E R z) = 0 := by
  have hc : Continuous (shift y s d e) := by
    apply continuous_pi
    intro i
    unfold shift
    fun_prop
  obtain ⟨z,hz,he⟩ := hS.compact.exists_isMaxOn hne (hl.cont.comp hc).continuousOn
  obtain ⟨g,hg,hc',hd⟩ := hS.lift z hz
  have hmax : IsLocalMax (fun t => L (shift y s d e (g t))) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change L (shift y s d e (g t)) ≤ L (shift y s d e (g 0))
    rw [hg]
    exact he (hc' t)
  have h := hd 0
  rw [hg] at h
  have dh : HasDerivAt (fun t => shift y s d e (g t)) (s • velocity k m E R z) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    exact ((((hasDerivAt_pi.mp h i).sub_const (y i)).const_mul s).sub_const
      (d * y i)).sub_const (if i = 3 then e else 0)
  exact ⟨z,hz,fun _ hx => he hx,hmax.hasDerivAt_eq_zero (hl.diff _ _ dh)⟩

/-- At a positive maximum of the first occupation, the four peak
inequalities would send more flux back to free EnvZ than can leave it. -/
theorem compare (hk : ∀ i, 0 < k i) (hm : 0 < m) (hr : 0 < r)
    {z t c p : ℝ}
    (hz : (k 1 + k 2 + m) * z ≤ k 3 * t + k 7 * c)
    (ht : (k 3 + k 4 + m) * t ≤ k 2 * z)
    (hc : (k 6 + k 7 + m) * c ≤ k 5 * r * p)
    (hp : (k 5 * r + m) * p ≤ k 4 * t + k 6 * c) : z ≤ 0 := by
  by_contra! h
  have h₁ : k 2 * z < k 3 * t + k 7 * c := by
    linarith only [hz,mul_pos hm h,mul_pos (hk 1) h]
  have h₂ : 0 < c := by
    by_contra! h'
    have h₃ : 0 < t := pos_of_mul_pos_right (by
      linarith only [h₁,mul_pos (hk 2) h,mul_nonpos_of_nonneg_of_nonpos (hk 7).le h'] :
        0 < k 3 * t) (hk 3).le
    linarith only [ht,h₁,mul_nonpos_of_nonneg_of_nonpos (hk 7).le h',
      mul_pos (hk 4) h₃,mul_pos hm h₃]
  have h₃ : 0 < p := pos_of_mul_pos_right
    ((mul_pos (add_pos (add_pos (hk 6) (hk 7)) hm) h₂).trans_le hc) (mul_pos (hk 5) hr).le
  have h₄ : 0 < t := pos_of_mul_pos_right (by
    linarith only [hc,hp,mul_pos hm h₃,mul_pos hm h₂,mul_pos (hk 7) h₂] :
      0 < k 4 * t) (hk 4).le
  linarith only [h₁,ht,hc,hp,mul_pos hm h₃,mul_pos hm h₂,mul_pos hm h₄]


/-- A rate-independent one-sided comparison for the whole non-ADP pool. -/
theorem one_side (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (hd : 0 ≤ d) (he : 0 ≤ e)
    (ha : ∀ v ∈ S, s * (v 0 - y 0) ≤ d * y 0)
    (hb : ∀ v ∈ S, -(e * y 4) ≤ s * (v 3 * (v 4 - y 4))) (hx : x ∈ S) :
    s * (outside x - outside y) ≤ d * outside y + e := by
  obtain ⟨a,b,c,h⟩ := linear k (y 4)
  obtain ⟨z,hz,mz,ez⟩ := a.maximum hS ⟨x,hx⟩ y s d e
  obtain ⟨t,ht,mt,et⟩ := b.maximum hS ⟨x,hx⟩ y s d e
  obtain ⟨u,hu,mu,eu⟩ := c.maximum hS ⟨x,hx⟩ y s d e
  obtain ⟨p,hp,mp,ep⟩ := h.maximum hS ⟨x,hx⟩ y s d e
  let ξ := shift y s d e
  have aux (v) (hv : v ∈ S) := shifted hk hm hy hd he (ha v hv) (hb v hv)
  have hz' := (aux z hz).1
  have ht' := (aux t ht).2.1
  have hu' := (aux u hu).2.2.1
  have hp' := (aux p hp).2.2.2
  have hi : Z k (ξ z) ≤ 0 := by
    apply Passage.compare hk hm (hy.1 4) (t := T k (ξ t)) (c := C k (ξ u))
      (p := P k (y 4) (ξ p))
    all_goals unfold ξ
    · obtain ⟨a₀,a₁,a₂,_⟩ := rows hk (hy.1 4) (shift y s d e z)
      linarith only [hz',ez,a₀,a₁,a₂,mul_le_mul_of_nonneg_left (mt z hz) (hk 3).le,
        mul_le_mul_of_nonneg_left (mu z hz) (hk 7).le]
    · have hi := (rows hk (hy.1 4) (shift y s d e t)).2.1
      linarith only [ht',et,hi,mul_le_mul_of_nonneg_left (mz t ht) (hk 2).le]
    · obtain ⟨_,_,a₂,a₃⟩ := rows hk (hy.1 4) (shift y s d e u)
      linarith only [hu',eu,a₂,a₃,mul_le_mul_of_nonneg_left (mp u hu) (mul_pos (hk 5) (hy.1 4)).le]
    have hi := (rows hk (hy.1 4) (shift y s d e p)).2.2.2
    linarith only [hp',ep,hi,mul_le_mul_of_nonneg_left (mt p hp) (hk 4).le,
      mul_le_mul_of_nonneg_left (mu p hp) (hk 6).le]
  have hs := mul_nonpos_of_nonneg_of_nonpos (hk 1).le ((mz x hx).trans hi)
  rw [(rows hk (hy.1 4) _).1] at hs
  norm_num [shift] at hs
  unfold outside
  linarith only [hs]

theorem absolute (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i)) (hd : 0 ≤ d) (he : 0 ≤ e)
    (ha : M 0 + M 6 ≤ d * y 0)
    (hb : ∀ v ∈ S, v 3 * |v 4 - y 4| ≤ e * y 4) :
    M 0 ≤ d * outside y + e := by
  obtain ⟨z,hz,hmz⟩ := (h 0).attained
  have aux (s : ℝ) (hs : |s| = 1) : s * (outside z - outside y) ≤ d * outside y + e := by
    apply one_side hk hm hy hS hd he _ _ hz
    · intro v hv
      apply (le_abs_self _).trans
      rw [abs_mul,hs,one_mul]
      have hi : v 0 - y 0 = obs y 0 v - obs y 6 v := by norm_num [obs,Filters.read]
      rw [hi]
      exact (abs_sub _ _).trans ((add_le_add ((h 0).bound v hv) ((h 6).bound v hv)).trans ha)
    intro v hv
    apply (abs_le.mp _).1
    rw [abs_mul,hs,one_mul,abs_mul,abs_of_nonneg (hS.nonneg v hv 3)]
    exact hb v hv
  have hi : obs y 0 z = -(outside z - outside y) := by
    have hz₀ : z 0 + z 1 + z 2 + z 3 + z 5 + z 7 = E := congrFun (hS.totals z hz) 0
    have hy₀ : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
      congrFun (equilibrium_totals hm y hy.2) 0
    norm_num [obs,Filters.read,outside]
    linarith only [hz₀,hy₀]
  rw [← hmz,hi,abs_neg,abs_le]
  constructor <;> linarith only [aux 1 abs_one,aux (-1) (by norm_num)]

end LeanTheory.CRN.Design.Critical.Driven.Passage
