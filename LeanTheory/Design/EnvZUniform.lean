/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import Mathlib.Analysis.ODE.Gronwall
public import LeanTheory.Design.EnvZInitial
public import LeanTheory.Theory.Stability.FamilyLimit

/-! # Uniform attraction for sets of initial concentrations -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

open Filter Set Phase LimitPaths
open scoped Topology

/-- A compact set of initial data gives one box for all future times. -/
theorem common_box (k : Fin 11 → ℝ) (m E R : ℝ) (hm : 0 ≤ m)
    (A : Set (Fin 8 → ℝ)) (hc : IsCompact A) :
    ∃ D : ℝ, ∀ y : ℝ → Fin 8 → ℝ, y 0 ∈ A → (∀ t, 0 ≤ t → 0 ≤ y t) →
      (∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) →
      ∀ t, 0 ≤ t → y t ∈ Icc 0 (fun _ => E + D + (R + D)) ∧
        ∀ i, |envzCons (y t) i - ![E, R] i| ≤ D * Real.exp (-(m * t)) := by
  have h : Continuous (fun z => envzCons z - ![E, R]) :=
    envzCons.continuous_of_finiteDimensional.sub continuous_const
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn h.continuousOn
  refine ⟨D,?_⟩
  intro y hy hn hd t ht
  have hd' (i) : |envzCons (y t) i - ![E, R] i| ≤ D * Real.exp (-(m * t)) := by
    rw [finite_totals k m E R y t ht (fun s hs => hd s hs.1) i,add_sub_cancel_left,
      abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm (envzCons (y 0) - ![E,R]) i).trans
      (hD _ hy)) (Real.exp_pos _).le
  have hle (i) : envzCons (y t) i ≤ ![E,R] i + D := by
    have hp := (norm_nonneg _).trans (hD _ hy)
    have he := mul_le_of_le_one_right hp
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hm ht)))
    linarith only [(abs_le.mp (hd' i)).2,he]
  have he : envzCons (y t) = ![envzCons (y t) 0,envzCons (y t) 1] := by
    funext i; fin_cases i <;> rfl
  exact ⟨⟨hn t ht,fun i => ((species_bound _ _ _ he (hn t ht)).2 i).trans
    (add_le_add (hle 0) (hle 1))⟩,hd'⟩

/-- Compatibility of initial data, including the closed exception. -/
def admissible (m E R : ℝ) (z : Fin 8 → ℝ) : Prop :=
  0 ≤ z ∧ (m = 0 → envzCons z = ![E, R] ∧ (z 6 < R ∨ z 3 < E))

private theorem closed_control (k : Fin 11 → ℝ) (E R : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (he : 0 < E) (hx : Growth.PositiveSteady k 0 E R x)
    (l : Potential (freeze k x hk hx.1) (k 10)) (tx : envzCons x = ![E, R])
    (y : ℝ → Fin 8 → ℝ) (h₀ : envzCons (y 0) = ![E, R])
    (hn : ∀ t, 0 ≤ t → 0 ≤ y t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt y (velocity k 0 E R (y t)) t)
    (b : ℝ) (hb : 0 ≤ b) : l.W (y b) ≤ max (x 6 + E) (l.W (y 0)) := by
  have hr := potential_rate k 0 E R x hk hx l tx
  rw [zero_mul] at hr
  have hz := (mul_eq_zero.mp hr).resolve_right he.ne'
  apply upper_barrier (fun t => l.W (y t)) (fun t => l.W (velocity k 0 E R (y t))) 0 b _ hb
  · exact fun t ht => l.derivative _ _ _ (hasDerivAt_pi.mp (hd t ht.1))
  intro t ht high
  have hy : envzCons (y t) = ![E, R] := by
    funext i
    rw [finite_totals k 0 E R y t ht.1 (fun s hs => hd s hs.1) i,h₀]
    simp
  have hh := potential_balance k 0 E R x (y t) hk hx.1 l hy
  rw [hz] at hh
  have hl := (l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le) _ (hn t ht.1) hy).1
  have hgt : 0 < y t 6 - x 6 := by unfold Potential.W at high; linarith
  have hq := mul_pos (hk 8) (div_pos (hk 10) (add_pos (hk 9) (hk 10)))
  simp only [zero_mul,add_zero,zero_sub,zero_div] at hh
  rw [hh]
  exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hq.le (hn t ht.1 0)) hgt.le)


/-- For a family starting in a compact admissible set the limit is
independent of the trajectory label, which may vary with time. -/
theorem family_convergence {ι : Type*} (k : Fin 11 → ℝ) (m E R f : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 30 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (hcomp : ratio k + 9 * (m / (k 9 + k 10)) ≤ 6 / 5 ∨ turnoverTest k R ∨ removalTest k m E R f)
    (A : Set (Fin 8 → ℝ)) (hc : IsCompact A) (ha : ∀ z ∈ A, admissible m E R z)
    (y : ι → ℝ → Fin 8 → ℝ) (hy : ∀ i, y i 0 ∈ A) (hn : ∀ i t, 0 ≤ t → 0 ≤ y i t)
    (hd : ∀ i t, 0 ≤ t → HasDerivAt (y i) (velocity k m E R (y i t)) t) :
    Tendsto (Function.uncurry y) (late ι) (𝓝 x) := by
  obtain ⟨l,ρ,a,b,N,B,hρ,h₀,h₁,ha',hb,hn',hN,hB,hs⟩ :=
    measured_test k m E R f x hk hm hE hx tx hR hf hf₀ hf₁ hcomp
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
  have hbar (e : m = 0) (z) (hz : z ∈ S) : l.W z < R + E := by
    subst m
    have cw : Continuous l.W := by unfold Potential.W Potential.L; fun_prop
    have hne : A.Nonempty := by
      obtain ⟨p,_⟩ := (show ∃ᶠ _ in late ι, True from
        (show MapClusterPt z (late ι) (Function.uncurry y) from hz).frequently
          (univ_mem : univ ∈ 𝓝 z)).exists
      exact ⟨_,hy p.1⟩
    obtain ⟨u,hu,hmax⟩ := hc.exists_isMaxOn hne cw.continuousOn
    have hst := (ha u hu).2 rfl
    have hlt := l.start (hk 10).le (le_add_of_nonneg_left (hk 9).le) u
      (ha u hu).1 hst.1 hst.2
    have h₄ : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
    have hlt' : x 6 + E < R + E := by linarith [hx.1 4,hx.1 5,hx.1 7]
    refine lt_of_le_of_lt ?_ (max_lt hlt' hlt)
    apply (isClosed_le cw continuous_const).mem_of_mapClusterPt hz
    filter_upwards [he] with p hp
    exact (closed_control k E R x hk hE hx l tx _ ((ha _ (hy p.1)).2 rfl).1
      (hn p.1) (hd p.1) p.2 hp).trans (max_le_max le_rfl (hmax (hy p.1)))
  have cv := (smooth_velocity k m E R).continuous
  apply hK.tendsto_nhds_of_unique_mapClusterPt hm'
  exact fun w _ hw => gain_core k m E R ρ x hk hm hE (by linarith) hx tx l hρ h₀ h₁
    a b N ha' hb hn' hN B hB hs S hS htots hbar (family_lift _ cv y K hK box hd) w hw

/-- A single settling time suffices for all starts in any compact
admissible set, including off-target starting totals at positive dilution. -/
theorem measured_uniform (k : Fin 11 → ℝ) (m E R f : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 30 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (hcomp : ratio k + 9 * (m / (k 9 + k 10)) ≤ 6 / 5 ∨ turnoverTest k R ∨ removalTest k m E R f)
    (A : Set (Fin 8 → ℝ)) (hc : IsCompact A) (ha : ∀ z ∈ A, admissible m E R z)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ y : ℝ → Fin 8 → ℝ, y 0 ∈ A →
      (∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) →
      ∀ t, T ≤ t → dist (y t) x < ε := by
  let I := {y : ℝ → Fin 8 → ℝ // y 0 ∈ A ∧
    ∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t}
  have hn (i : I) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ i.val t :=
    Forward.nonnegative (smooth_velocity k m E R) (inward k m E R hk hm hE (by linarith))
      i.val (ha _ i.property.1).1 t ht (fun s hs => i.property.2 s hs.1)
  have hl := family_convergence k m E R f x hk hm hE hx tx hR hf hf₀ hf₁ hcomp A hc ha
    (fun i : I => i.val) (fun i => i.property.1) hn (fun i => i.property.2)
  have h := eventually_comap.mp (hl.eventually (Metric.ball_mem_nhds x hε))
  obtain ⟨T,hT⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 0))
  exact ⟨T,(hT T le_rfl).2,fun y hy hd t ht => (hT t ht).1 (⟨y,hy,hd⟩,t) rfl⟩

/-- Lyapunov stability relative to the nonnegative orthant, restricted
to the conserved class only when dilution vanishes. -/
theorem measured_stable (k : Fin 11 → ℝ) (m E R f : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 30 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (hcomp : ratio k + 9 * (m / (k 9 + k 10)) ≤ 6 / 5 ∨ turnoverTest k R ∨ removalTest k m E R f)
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
  obtain ⟨T,hT,H⟩ := measured_uniform k m E R f x hk hm hE hx tx hR hf hf₀ hf₁ hcomp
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

end LeanTheory.CRN.Design.Sensor
