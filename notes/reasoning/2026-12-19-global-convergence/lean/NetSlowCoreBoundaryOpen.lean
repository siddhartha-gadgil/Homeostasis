import NetSlowCoreBoundaryProjection
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Critical Sensor

theorem open_safe {q : Robust.Params} (h : legal q) (a : safe q) :
    ∀ᶠ u in 𝓝 q, safe u := by
  by_contra no
  have cl : q ∈ closure {u | ¬safe u} := by
    rw [mem_closure_iff_frequently]
    exact not_eventually.mp no
  obtain ⟨w,hw,lim⟩ := mem_closure_iff_seq_limit.mp cl
  have hv : ∀ u ∈ insert q (range w), legal u := by
    intro u hu
    rcases hu with e|⟨i,rfl⟩
    · exact e.symm ▸ h
    by_contra bad
    exact hw i (fun v => (bad v).elim)
  have c := compact_failures lim.isCompact_insert_range hv
  have b := c.isClosed.mem_of_tendsto lim
    (Eventually.of_forall fun i => ⟨Or.inr (mem_range_self i),hw i⟩)
  exact b.2 a

theorem robust_global (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (a : Cut.ClassGlobal k m E R) :
    ∃ δ > (0:ℝ), ∀ {j : Nine.Rates} {n F H : ℝ},
      dist (j,n,F,H) ((k,m,E,R) : Robust.Params) < δ →
      (∀ i, 0 < j i) → 0 ≤ n → 0 < F → 0 < H →
      Cut.ClassGlobal j n F H := by
  have ev := open_safe (q := (k,m,E,R)) ⟨hk,hm,he,hr⟩ (fun _ _ => a)
  have sup : ∀ᶠ q in 𝓝 ((k,m,E,R) : Robust.Params), q.2.1 = 0 → Growth.Y q.1 < q.2.2.2 := by
    rcases hm.eq_or_lt with e|e
    · obtain ⟨p,hp,tp,_⟩ := a
      have hy := above hk hp tp e.symm
      have t : ContinuousAt (fun q : Robust.Params => Growth.Y q.1) (k,m,E,R) :=
        (setpoint_cont hk).comp (f := Prod.fst) (x := (k,m,E,R)) continuous_fst.continuousAt
      have c : Continuous (fun q : Robust.Params => q.2.2.2) := by fun_prop
      filter_upwards [t.tendsto.eventually_lt (c.continuousAt (x := (k,m,E,R))).tendsto hy] with q h _
      exact h
    have c : Continuous (fun q : Robust.Params => q.2.1) := by fun_prop
    filter_upwards [(c.continuousAt (x := (k,m,E,R))).eventually (lt_mem_nhds e)] with q h z
    exact ((show 0 < q.2.1 from h).ne' z).elim
  obtain ⟨δ,pd,near⟩ := Metric.mem_nhds_iff.mp (ev.and sup)
  refine ⟨δ,pd,?_⟩
  intro j n F H d hj hn hf hh
  have w := near (a := (j,n,F,H)) d
  exact w.1 ⟨hj,hn,hf,hh⟩ w.2

#print axioms open_safe
#print axioms robust_global
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
