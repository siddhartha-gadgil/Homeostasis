import VariationReach
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory

open Binding

def Active (z : Covector Species) := z (C-U) ≠ 0 ∨ z (H-A) ≠ 0

theorem global_of_binding (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (cert : ∀ M ≥ m, Robust.good (k,M,E,R) ∨
      ∀ (S : Set Species) (h : Minimal (invariant k M E R) S),
        (∀ x ∈ S, velocity k M E R x ≠ 0) →
        ∃ d : Projection, ∀ u : d.normals k M E R S, Active u.val.2 →
          ∃ g ∈ d.gradients h.1, 0 ≤ g ∧ 0 < g u) :
    Robust.good (k,m,E,R) := by
  by_contra bad
  obtain ⟨M,_,S,mm,fail,_,min,no,_,_,_,_,all⟩ := fixed_obstruction hk hm he hr bad
  obtain ⟨d,c⟩ := (cert M mm).resolve_left fail S min no
  let := isCompact_iff_compactSpace.mp (d.compact (k := k) (m := M) (E := E) (R := R) min.1.1.compact)
  obtain ⟨μ,prob,b⟩ := d.common min.1 all
  have a : Projection.moments μ := by
    intro w hw v hv
    let g : C(d.normals k M E R S,ℝ) :=
      ⟨fun u => Projection.rate k M E R w v u.val,
        (Projection.rate_cont k M E R hw v).comp continuous_subtypeVal⟩
    refine b g ⟨Projection.energy w v,Projection.energy_test hw hv,?_⟩
    intro u _ hz _
    exact (Projection.rate_eq k M E R hw v u).trans (d.scaled_rate k M E R w hv u hz)
  have inactive (u) (hu : u ∈ μ.support) : ¬Active u.val.2 := by
    intro act
    obtain ⟨g,hg,nn,pos⟩ := c u act
    have ae := (integral_eq_zero_iff_of_nonneg nn
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp
        (b g hg)
    exact pos.ne' (Measure.support_subset_of_isClosed (isClosed_eq g.continuous continuous_const) ae hu)
  exact either_input min.1.1.compact a hk
    ⟨fun u hu => Classical.byContradiction (fun ne => inactive u hu (.inl ne)),
      fun u hu => Classical.byContradiction (fun ne => inactive u hu (.inr ne))⟩

#print axioms global_of_binding
end
end GlobalEnvZ.Variation
