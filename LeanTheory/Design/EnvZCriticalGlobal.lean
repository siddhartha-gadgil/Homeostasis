/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZCriticalLimit
public import LeanTheory.Design.EnvZConvergence

/-! # Global asymptotic stability in the critical abundance band -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical

open Phase Sensor Filter Set LimitPaths
open scoped Topology

variable {k : Fin 11 → ℝ} {E R m : ℝ}

/-- A closed supercritical class cannot approach the fully phosphorylated
boundary unless the solution starts there. -/
theorem persistence (hk : ∀ i, 0 < k i)
    (y : ℝ → State) (h₀ : envzCons (y 0) = ![E, R])
    (hn : ∀ t, 0 ≤ t → 0 ≤ y t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt y (velocity k 0 E R (y t)) t)
    (b : ℝ) (hb : 0 ≤ b) : min (R - Growth.Y k) (W k (y 0)) ≤ W k (y b) := by
  have h := upper_barrier (fun t => -W k (y t)) (fun t => -W k (velocity k 0 E R (y t)))
    0 b (-(R - Growth.Y k)) hb
    (fun t ht => (W_deriv y _ t (hasDerivAt_pi.mp (hd t ht.1))).neg) (by
      intro t ht hh
      have hx : envzCons (y t) = ![E, R] := by
        funext i
        rw [finite_totals k 0 E R _ t ht.1 (fun s h => hd s h.1) i,h₀]
        simp
      have hr : y t 4 + y t 5 + y t 6 + y t 7 = R := congrFun hx 1
      have hp : ∀ i, 0 ≤ y t i := hn _ ht.1
      have hu : Growth.Y k ≤ y t 6 := by
        linarith only [hr,hh,(lower hk _ hp).2,hp 0,hp 1,mul_nonneg (coeff hk).2.1.le (hp 2)]
      rw [drift hk,zero_mul,add_zero]
      exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (coeff hk).2.2.2.le (hp 0))
        (sub_nonneg.mpr hu)))
  rcases le_max_iff.mp h with h|h
  · exact (min_le_left _ _).trans (neg_le_neg_iff.mp h)
  · exact (min_le_right _ _).trans (neg_le_neg_iff.mp h)

theorem family {ι : Type*} (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hs : m = 0 → Growth.Y k < R)
    (A : Set State) (hc : IsCompact A) (ha : ∀ z ∈ A, admissible m E R z)
    (y : ι → ℝ → State) (hy : ∀ i, y i 0 ∈ A) (hn : ∀ i t, 0 ≤ t → 0 ≤ y i t)
    (hd : ∀ i t, 0 ≤ t → HasDerivAt (y i) (velocity k m E R (y i t)) t) :
    ∃ S : Set State, Core k m E R S ∧ (m = 0 → ∀ z ∈ S, 0 < W k z) ∧
      (Nonempty ι → S.Nonempty) ∧
      ∀ x, (∀ z ∈ S, z = x) → Tendsto (Function.uncurry y) (late ι) (𝓝 x) := by
  obtain ⟨D,hD⟩ := common_box k m E R hm A hc
  let K : Set (Fin 8 → ℝ) := Icc 0 (fun _ => E + D + (R + D))
  have hK : IsCompact K := isCompact_Icc
  have box (i t) (ht : 0 ≤ t) : y i t ∈ K := (hD _ (hy i) (hn i) (hd i) t ht).1
  have ht : Tendsto (Prod.snd : ι × ℝ → ℝ) (late ι) atTop := tendsto_comap
  have he : ∀ᶠ p in late ι, 0 ≤ p.2 := ht.eventually (eventually_ge_atTop 0)
  have hm' : ∀ᶠ p in late ι, Function.uncurry y p ∈ K := he.mono fun p hp => box _ _ hp
  let S := {z | MapClusterPt z (late ι) (Function.uncurry y)}
  have hsub : S ⊆ K := fun _ hz => hK.isClosed.mem_of_mapClusterPt hz hm'
  have hS := hK.of_isClosed_subset isClosed_setOfPred_clusterPt hsub
  have htots (z) (hz : z ∈ S) : envzCons z = ![E, R] ∧ ∀ i, 0 ≤ z i := by
    refine ⟨?_,(hsub hz).1⟩
    rcases hm.eq_or_lt with e|e
    · apply (isClosed_eq envzCons.continuous_of_finiteDimensional
        (continuous_const (y := ![E,R]))).mem_of_mapClusterPt hz
      filter_upwards [he] with p hp
      change envzCons (y p.1 p.2) = ![E,R]
      funext i
      rw [finite_totals k m E R _ p.2 hp (fun t h => hd p.1 t h.1) i,
        ((ha _ (hy p.1)).2 e.symm).1]
      simp
    funext i
    have hlim := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (ht.const_mul_atTop e)).const_mul D
    rw [mul_zero] at hlim
    have hcont : Continuous (fun w => |envzCons w i - ![E,R] i|) :=
      (((continuous_apply i).comp envzCons.continuous_of_finiteDimensional).sub
        continuous_const).abs
    have hle : |envzCons z i - ![E,R] i| ≤ 0 := by
      change MapClusterPt z (comap Prod.snd atTop) (Function.uncurry y) at hz
      obtain ⟨ψ,hψ,hψ'⟩ := hz.exists_seq_tendsto
      apply le_of_tendsto_of_tendsto (hcont.continuousAt.tendsto.comp hψ) (hlim.comp hψ')
      filter_upwards [hψ'.eventually he] with j hj
      exact (hD _ (hy (ψ j).1) (hn _) (hd _) _ hj).2 i
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  refine ⟨S,⟨hS,fun z hz => (htots z hz).1,fun z hz => (htots z hz).2,?_⟩,?_,?_,?_⟩
  · intro z hz
    obtain ⟨g,hg,hcl,dg⟩ := family_lift _ (smooth_velocity k m E R).continuous y K hK box hd z hz
    exact ⟨g,hg,hcl,fun t => hasDerivAt_pi.mpr (dg t)⟩
  · intro e z hz
    subst m
    have hne : A.Nonempty := by
      obtain ⟨p,_⟩ := (show ∃ᶠ _ in late ι, True from
        (show MapClusterPt z (late ι) (Function.uncurry y) from hz).frequently
          (univ_mem : univ ∈ 𝓝 z)).exists
      exact ⟨_,hy p.1⟩
    obtain ⟨u,hu,hmin⟩ := hc.exists_isMinOn hne (continuous_W k).continuousOn
    obtain ⟨ht,hlt⟩ := (ha u hu).2 rfl
    have hp : 0 < W k u := by
      refine lt_of_le_of_ne (lower hk u (ha u hu).1).1 ?_
      intro h
      have heq := W_zero hk u (ha u hu).1 ht h.symm
      simp [heq,corner] at hlt
    apply lt_of_lt_of_le (lt_min (sub_pos.mpr (hs rfl)) hp)
    apply (isClosed_le continuous_const (continuous_W k)).mem_of_mapClusterPt hz
    filter_upwards [he] with p hp
    exact le_trans (min_le_min le_rfl (hmin (hy p.1))) (persistence hk _
      ((ha _ (hy p.1)).2 rfl).1 (hn p.1) (hd p.1) p.2 hp)
  · rintro ⟨i⟩
    have hh : Tendsto (fun t : ℝ => (i,t)) atTop (late ι) :=
      tendsto_comap_iff.mpr tendsto_id
    have := hh.neBot
    obtain ⟨z,_,hz⟩ := hK.exists_mapClusterPt_of_frequently hm'.frequently
    exact ⟨z,hz⟩
  · intro x hx
    exact hK.tendsto_nhds_of_unique_mapClusterPt hm' (fun z _ hz => hx z hz)

/-- Singleton property tested on complete trajectories. -/
def Isolated (k : Fin 11 → ℝ) (m E R : ℝ) :=
  ∀ S : Set State, Core k m E R S → (m = 0 → ∀ z ∈ S, 0 < W k z) → S.Subsingleton

/-- A common steady state for all bounded complete trajectories in the class. -/
def Attractor (k : Fin 11 → ℝ) (m E R : ℝ) (x : State) :=
  ∀ S : Set State, Core k m E R S → (m = 0 → ∀ z ∈ S, 0 < W k z) → ∀ z ∈ S, z = x

theorem attractor (hk : ∀ i, 0 < k i) (hE : 0 < E) (hR : 0 < R) (hm : 0 ≤ m)
    (hs : m = 0 → Growth.Y k < R) (hi : Isolated k m E R) :
    ∃ x, Attractor k m E R x ∧ envzCons x = ![E, R] ∧ (∀ i, 0 ≤ x i) ∧
      (m = 0 → 0 < W k x) ∧ velocity k m E R x = 0 := by
  let z : State := ![0,E,0,0,R,0,0,0]
  have hz : admissible m E R z := by
    refine ⟨?_,fun _ => ⟨?_,Or.inl hR⟩⟩
    · intro i
      fin_cases i <;> norm_num [z] <;> positivity
    · funext i
      fin_cases i <;> norm_num [z,envzCons]
  obtain ⟨y,hy,hd,hn,_⟩ := initial_value k m E R hk hm hE hR z hz.1
  obtain ⟨S,hS,hb,he,_⟩ := family hk hm hs {z} isCompact_singleton
    (by simpa) (fun _ : Unit => y) (fun _ => hy) (fun _ => hn) (fun _ => hd)
  obtain ⟨x,hx⟩ := he inferInstance
  refine ⟨x,?_,hS.totals x hx,hS.nonneg x hx,fun e => hb e x hx,?_⟩
  · intro T hT hb' u hu
    have hU : Core k m E R (S ∪ T) := by
      refine ⟨hS.compact.union hT.compact,?_,?_,?_⟩
      · exact fun v hv => hv.elim (hS.totals v) (hT.totals v)
      · exact fun v hv => hv.elim (hS.nonneg v) (hT.nonneg v)
      intro v hv
      rcases hv with hv|hv
      · obtain ⟨g,hg,hcl,dg⟩ := hS.lift v hv
        exact ⟨g,hg,fun t => Or.inl (hcl t),dg⟩
      obtain ⟨g,hg,hcl,dg⟩ := hT.lift v hv
      exact ⟨g,hg,fun t => Or.inr (hcl t),dg⟩
    exact hi _ hU (fun e v hv => hv.elim (hb e v) (hb' e v)) (Or.inr hu) (Or.inl hx)
  obtain ⟨g,hg,hcl,dg⟩ := hS.lift x hx
  have h : g = fun _ => x := funext fun t => hi S hS hb (hcl t) hx
  have d := dg 0
  rw [hg,h] at d
  exact d.unique (hasDerivAt_const _ _)


theorem interior (hk : ∀ i, 0 < k i) (hE : 0 < E) (hR : 0 < R) (hm : 0 ≤ m)
    (x : State) (ht : envzCons x = ![E, R]) (hn : ∀ i, 0 ≤ x i)
    (hw : m = 0 → 0 < W k x) (hv : velocity k m E R x = 0) :
    Growth.PositiveSteady k m E R x := by
  have h : Growth.Steady k m E R x := fun i => congrFun hv i
  have h₀ : 0 < x 0 := by
    rcases hm.eq_or_lt with e|e
    · subst m
      have hs : Core k 0 E R {x} := by
        refine ⟨isCompact_singleton,by simpa,by simpa,?_⟩
        rintro z (rfl : z = x)
        refine ⟨fun _ => z,rfl,fun _ => rfl,?_⟩
        intro t
        rw [hv]
        exact hasDerivAt_const _ _
      exact Core.adp hk hE hs _ rfl (hw rfl)
    by_contra! ha
    have ha' := le_antisymm ha (hn 0)
    have h₁ : x 1 = 0 := by
      have he := h 0
      simp [-mul_eq_zero,envz_field,ha'] at he
      by_contra hh
      linarith only [he,mul_nonneg (hk 9).le (hn 7),mul_nonneg (hk 10).le (hn 7),
        mul_pos (hk 1) (lt_of_le_of_ne (hn 1) (Ne.symm hh))]
    have he := h 1
    simp [-mul_eq_zero,envz_field,ha',h₁] at he
    linarith only [he,mul_nonneg (hk 3).le (hn 2),mul_nonneg (hk 7).le (hn 5),mul_pos e hE]
  refine ⟨interior_steady k m E R x hk hm hE h hn h₀ ?_,h⟩
  by_contra! ha
  have h₄ := le_antisymm ha (hn 4)
  have he := h 4
  have he : k 10 * x 7 + k 6 * x 5 + m * R = 0 := by
    simpa [-mul_eq_zero,envz_field,h₄] using he
  have h₅ : x 5 = 0 := by
    by_contra hh
    linarith only [he,mul_nonneg (hk 10).le (hn 7),mul_nonneg hm hR.le,
      mul_pos (hk 6) (lt_of_le_of_ne (hn 5) (Ne.symm hh))]
  have h₇ : x 7 = 0 := by
    by_contra hh
    linarith only [he,mul_nonneg (hk 6).le (hn 5),mul_nonneg hm hR.le,
      mul_pos (hk 10) (lt_of_le_of_ne (hn 7) (Ne.symm hh))]
  have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun ht 1
  have h₆ : x 6 = R := by linarith
  have he' := h 7
  apply (mul_pos (mul_pos (hk 8) h₀) hR).ne'
  simpa [-mul_eq_zero,envz_field,h₆,h₇] using he'

theorem uniform (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E) (hR : 0 < R)
    (hs : m = 0 → Growth.Y k < R) (x : State) (hat : Attractor k m E R x) :
    ∀ A : Set State, IsCompact A → (∀ z ∈ A, admissible m E R z) →
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ y : ℝ → State, y 0 ∈ A →
      (∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) →
      ∀ t, T ≤ t → dist (y t) x < ε := by
  intro A hc ha ε hε
  let I := {y : ℝ → Fin 8 → ℝ // y 0 ∈ A ∧
    ∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t}
  have hn (i : I) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ i.val t :=
    Forward.nonnegative (smooth_velocity k m E R) (inward k m E R hk hm hE (by linarith))
      i.val (ha _ i.property.1).1 t ht (fun s hs => i.property.2 s hs.1)
  obtain ⟨S,hS,hb,_,hl⟩ := family hk hm hs A hc ha
    (fun i : I => i.val) (fun i => i.property.1) hn (fun i => i.property.2)
  have hl := hl x (hat S hS hb)
  have h := eventually_comap.mp (hl.eventually (Metric.ball_mem_nhds x hε))
  obtain ⟨T,hT⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 0))
  exact ⟨T,(hT T le_rfl).2,fun y hy hd t ht => (hT t ht).1 (⟨y,hy,hd⟩,t) rfl⟩

theorem stable (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E) (hR : 0 < R)
    (hs : m = 0 → Growth.Y k < R) (x : State) (hat : Attractor k m E R x)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ → Fin 8 → ℝ, 0 ≤ y 0 →
      (m = 0 → envzCons (y 0) = ![E, R]) → dist (y 0) x < δ →
      (∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) →
      ∀ t, 0 ≤ t → dist (y t) x < ε := by
  let r := (R - x 6) / 2
  have hr : 0 < r := by
    have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
    unfold r
    linarith [hx.1 4,hx.1 5,hx.1 7]
  let A := Metric.closedBall x r ∩ Ici 0 ∩ {z | m = 0 → envzCons z = ![E, R]}
  have hA : IsCompact A := by
    apply ((isCompact_closedBall x r).inter_right isClosed_Ici).inter_right
    by_cases h : m = 0
    · simpa only [h,forall_true_left] using
        (isClosed_eq envzCons.continuous_of_finiteDimensional (continuous_const (y := ![E,R])))
    · simp [h]
  have ha (z) (hz : z ∈ A) : admissible m E R z := by
    refine ⟨hz.1.2,fun e => ⟨hz.2 e,Or.inl ?_⟩⟩
    have h := Metric.mem_closedBall.mp hz.1.1
    rw [dist_eq_norm] at h
    have hv := (norm_le_pi_norm (z - x) 6).trans h
    rw [Pi.sub_apply,Real.norm_eq_abs] at hv
    unfold r at hv hr
    linarith [(abs_le.mp hv).2]
  have hxa : x ∈ A := ⟨⟨Metric.mem_closedBall_self hr.le,fun i => (hx.1 i).le⟩,fun _ => tx⟩
  obtain ⟨T,hT,H⟩ := uniform hk hm hE hR hs x hat
    A hA ha ε hε
  obtain ⟨D,hD⟩ := common_box k m E R hm A hA
  let K : Set (Fin 8 → ℝ) := Icc 0 (fun _ => E + D + (R + D))
  have hK : IsCompact K := isCompact_Icc
  have hv := smooth_velocity k m E R
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (f := velocity k m E R) hK (fun z _ => by
      obtain ⟨L,U,hU,hl⟩ := (hv.contDiffAt (x := z)).exists_lipschitzOnWith
      exact ⟨L,U,mem_nhdsWithin_of_mem_nhds hU,hl⟩)
  have hdx (t : ℝ) : HasDerivAt (fun _ => x) (velocity k m E R x) t := by
    rw [show velocity k m E R x = 0 from funext hx.2]
    exact hasDerivAt_const _ _
  have hxK : x ∈ K := (hD (fun _ => x) hxa (fun _ _ i => (hx.1 i).le)
    (fun t _ => hdx t) 0 le_rfl).1
  refine ⟨min r (ε / Real.exp (L * T)),by positivity,?_⟩
  intro y hy ht hdist hd t ht₀
  have hyA : y 0 ∈ A := ⟨⟨Metric.mem_closedBall.mpr (lt_min_iff.mp hdist).1.le,hy⟩,ht⟩
  rcases le_total T t with h|h
  · exact H y hyA hd t h
  have hn (s) (hs : 0 ≤ s) : 0 ≤ y s :=
    Forward.nonnegative hv (inward k m E R hk hm hE (by linarith)) y hy s hs
      (fun u hu => hd u hu.1)
  have he := dist_le_of_trajectories_ODE_of_mem (v := fun _ => velocity k m E R)
    (s := fun _ => K) (a := 0) (b := T) (f := y) (g := fun _ => x)
    (fun _ _ => hL) (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hd s hs.1).hasDerivWithinAt)
    (fun s hs => (hD _ hyA hn hd s hs.1).1) continuousOn_const
    (fun s _ => (hdx s).hasDerivWithinAt) (fun _ _ => hxK) le_rfl t ⟨ht₀,h⟩
  rw [sub_zero] at he
  exact lt_of_le_of_lt (he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left h L.coe_nonneg)) dist_nonneg))
    ((lt_div_iff₀ (Real.exp_pos _)).mp (lt_min_iff.mp hdist).2)

/-- Positive equilibrium, global convergence, uniform attraction on compact
sets and Lyapunov stability for all kinetics near the critical total.
The closed case is taken on the supercritical side, excluding the corner. -/
theorem critical_global (hk : ∀ i, 0 < k i) (hE : 0 < E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m R : ℝ, 0 ≤ m → m < δ → 0 < R → |R - Growth.Y k| < δ →
      (m = 0 → Growth.Y k < R) →
      ∃ x : State, Growth.PositiveSteady k m E R x ∧ envzCons x = ![E, R] ∧
      (∀ y : ℝ → State, admissible m E R (y 0) →
        (∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) →
        Tendsto y atTop (𝓝 x)) ∧
      (∀ A : Set State, IsCompact A → (∀ z ∈ A, admissible m E R z) →
        ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ y : ℝ → State, y 0 ∈ A →
        (∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) →
        ∀ t, T ≤ t → dist (y t) x < ε) ∧
      (∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ y : ℝ → State, 0 ≤ y 0 →
        (m = 0 → envzCons (y 0) = ![E, R]) → dist (y 0) x < r →
        (∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) →
        ∀ t, 0 ≤ t → dist (y t) x < ε) := by
  obtain ⟨δ,hδ,hi⟩ := isolation hk hE
  refine ⟨δ,hδ,?_⟩
  intro m R hm hm' hR hr hs
  obtain ⟨x,hat,ht,hn,hw,hv⟩ := attractor hk hE hR hm hs (hi m R hm hm' hR hr)
  have hx := interior hk hE hR hm x ht hn hw hv
  have hu := uniform hk hm hE hR hs x hat
  refine ⟨x,hx,ht,?_,hu,stable hk hm hE hR hs x hat hx ht⟩
  intro y hy hd
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨T,_,hT⟩ := hu {y 0} isCompact_singleton (by simpa) ε hε
  exact ⟨T,hT y rfl hd⟩

end LeanTheory.CRN.Design.Critical
