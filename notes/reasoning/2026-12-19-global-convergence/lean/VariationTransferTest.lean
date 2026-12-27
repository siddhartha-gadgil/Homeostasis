import VariationBoth
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory

open Binding

theorem last_channels (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (bad : ¬Robust.good (k,m,E,R)) :
    ∃ M p T, m ≤ M ∧ ¬Robust.good (k,M,E,R) ∧
      Growth.PositiveSteady k M E R p ∧ (∃ h : Minimal (invariant k M E R) T,
      (∀ x ∈ T, velocity k M E R x ≠ 0) ∧ T ⊆ closure (basin k M E R p) ∧
      Disjoint T (basin k M E R p) ∧ (∀ n > M, Robust.good (k,n,E,R)) ∧
      (∃ y z, WholeAdjoint k M E R T y z ∧ (∃ t, z t (C-U) ≠ 0) ∧
        (Removal.admissible k M → ∃ t, z t (H-A) ≠ 0)) ∧
      ∀ d : Projection, ∃ μ : Measure (d.normals k M E R T), IsProbabilityMeasure μ ∧
        d.base μ = T ∧ (0 < ∫ u, (u.val.2 (C-U))^2 ∂μ) ∧
        (Removal.admissible k M → 0 < ∫ u, (u.val.2 (H-A))^2 ∂μ) ∧
        (∀ g ∈ d.gradients h.1, ∫ u, g u ∂μ = 0) ∧ Projection.moments μ) := by
  obtain ⟨M,p,T,mm,fail,eq,min,no,sub,dis,above,_,_⟩ := fixed_obstruction hk hm he hr bad
  have hp := hm.trans_le mm
  obtain ⟨q⟩ := model k E R (region_compact M E R)
  obtain ⟨x,z,a⟩ := q.adjoint hk hp he hr min.1 no above
  refine ⟨M,p,T,mm,fail,eq,min,no,sub,dis,above,⟨_,_,q.whole hk hp he hr min.1 no a,
    transfer_detected hk hp he hr min.1 no q a,Removal.detected hk hp he hr min.1 no q a⟩,fun d => ?_⟩
  obtain ⟨μ,prob,b⟩ := d.simultaneous q hp min.1 a (q.restriction hk hp he hr min.1 no a)
  have ann := fun g hg => b g (d.extend q hp min.1 hg)
  refine ⟨μ,prob,d.base_eq q hk hp he hr min no b,transfer_positive hk hp he hr min.1 no q b,
    Removal.removal_positive hk hp he hr min.1 no q b,ann,?_⟩
  intro w hw v hv
  let g : C(d.normals k M E R T,ℝ) :=
    ⟨fun u => Projection.rate k M E R w v u.val,
      (Projection.rate_cont k M E R hw v).comp continuous_subtypeVal⟩
  refine ann g ⟨Projection.energy w v,Projection.energy_test hw hv,?_⟩
  intro u _ hz _
  exact (Projection.rate_eq k M E R hw v u).trans (d.scaled_rate k M E R w hv u hz)

theorem last_transfer (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (bad : ¬Robust.good (k,m,E,R)) :
    ∃ M p T, m ≤ M ∧ ¬Robust.good (k,M,E,R) ∧
      Growth.PositiveSteady k M E R p ∧ (∃ h : Minimal (invariant k M E R) T,
      (∀ x ∈ T, velocity k M E R x ≠ 0) ∧ T ⊆ closure (basin k M E R p) ∧
      Disjoint T (basin k M E R p) ∧ (∀ n > M, Robust.good (k,n,E,R)) ∧
      (∃ y z, WholeAdjoint k M E R T y z ∧ ∃ t, z t (C-U) ≠ 0) ∧
      ∀ d : Projection, ∃ μ : Measure (d.normals k M E R T), IsProbabilityMeasure μ ∧
        d.base μ = T ∧ (0 < ∫ u, (u.val.2 (C-U))^2 ∂μ) ∧
        (∀ g ∈ d.gradients h.1, ∫ u, g u ∂μ = 0) ∧ Projection.moments μ) := by
  obtain ⟨M,p,T,mm,fail,eq,h,no,sub,dis,above,⟨y,z,a,t,_⟩,all⟩ :=
    last_channels hk hm he hr bad
  refine ⟨M,p,T,mm,fail,eq,h,no,sub,dis,above,⟨y,z,a,t⟩,fun d => ?_⟩
  obtain ⟨μ,pr,base,vis,_,ann,mom⟩ := all d
  exact ⟨μ,pr,base,vis,ann,mom⟩

theorem global_of_channel (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (cert : ∀ M ≥ m, Robust.good (k,M,E,R) ∨
      ∀ (S : Set Species) (h : Minimal (invariant k M E R) S),
        (∀ x ∈ S, velocity k M E R x ≠ 0) →
        ∃ (d : Projection) (v : Species), (v = C-U ∨ (v = H-A ∧ Removal.admissible k M)) ∧
          ∀ u : d.normals k M E R S, u.val.2 v ≠ 0 →
          ∃ g ∈ d.gradients h.1, 0 ≤ g ∧ 0 < g u) :
    Robust.good (k,m,E,R) := by
  by_contra bad
  obtain ⟨M,_,S,mm,fail,_,min,no,_,_,_,_,all⟩ := last_channels hk hm he hr bad
  obtain ⟨d,v,test,c⟩ := (cert M mm).resolve_left fail S min no
  let := isCompact_iff_compactSpace.mp (d.compact (k := k) (m := M) (E := E) (R := R) min.1.1.compact)
  obtain ⟨μ,prob,_,tr,rm,b,_⟩ := all d
  have pos : 0 < ∫ u, (u.val.2 v)^2 ∂μ := by
    rcases test with e | ⟨e,hf⟩
    · rwa [e]
    rw [e]
    exact rm hf
  apply pos.ne'
  apply integral_eq_zero_of_ae
  filter_upwards [Measure.support_mem_ae (μ := μ)] with u hu
  suffices u.val.2 v = 0 by simp [this]
  by_contra act
  obtain ⟨g,hg,nn,gt⟩ := c u act
  have ae := (integral_eq_zero_iff_of_nonneg nn
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp
      (b g hg)
  exact gt.ne' (Measure.support_subset_of_isClosed (isClosed_eq g.continuous continuous_const) ae hu)

theorem global_of_transfer (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (cert : ∀ M ≥ m, Robust.good (k,M,E,R) ∨
      ∀ (S : Set Species) (h : Minimal (invariant k M E R) S),
        (∀ x ∈ S, velocity k M E R x ≠ 0) →
        ∃ d : Projection, ∀ u : d.normals k M E R S, u.val.2 (C-U) ≠ 0 →
          ∃ g ∈ d.gradients h.1, 0 ≤ g ∧ 0 < g u) :
    Robust.good (k,m,E,R) := by
  apply global_of_channel hk hm he hr
  intro M mm
  refine (cert M mm).imp_right ?_
  intro a S h no
  obtain ⟨d,b⟩ := a S h no
  exact ⟨d,C-U,Or.inl rfl,b⟩

#print axioms last_channels
#print axioms global_of_channel
#print axioms last_transfer
#print axioms global_of_transfer
end
end GlobalEnvZ.Variation
