import AreaMinimal
namespace GlobalEnvZ.Area
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species} {p : Species}

variable {d : ℝ}

def ClosedStep (k : Nine.Rates) (m E R d : ℝ) (S : Set Species) :=
  IsCompact S ∧ S.Nonempty ∧ ∀ z, Orbit k m E R z → z 0 ∈ S → z d ∈ S

theorem step_minimal (h : ClosedStep k m E R d S) :
    ∃ T ⊆ S, Minimal (ClosedStep k m E R d) T := by
  apply zorn_superset_nonempty {T | ClosedStep k m E R d T} _ S h
  intro c sub chain ne
  have all (U) (hu : U ∈ c) : ClosedStep k m E R d U := sub hu
  have kc (U) (hu : U ∈ c) := (all U hu).1
  have cl (U) (hu : U ∈ c) := (kc U hu).isClosed
  have : Nonempty c := ne.to_subtype
  have n := IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
    (show IsChain (· ⊇ ·) c from chain.symm).directedOn (fun U hu => (all U hu).2.1) kc cl
  obtain ⟨U,hu⟩ := ne
  exact ⟨⋂₀ c,⟨(kc U hu).of_isClosed_subset (isClosed_sInter cl) (sInter_subset_of_mem hu),
    n,fun z o hz => mem_sInter.mpr fun V hv =>
      (all V hv).2.2 z o (mem_sInter.mp hz V hv)⟩,fun _ h => sInter_subset_of_mem h⟩

theorem sampled_recurrence (h : invariant k m E R S) (hd : 0 ≤ d) :
    ∃ z : ℝ → Species, (∀ t, z t ∈ S) ∧ (∀ t, HasDerivAt z (velocity k m E R (z t)) t) ∧
      MapClusterPt (z 0) atTop (fun n : ℕ => z (n*d)) := by
  have c := h.1
  have cs : ClosedStep k m E R d S := by
    refine ⟨c.compact,h.2,?_⟩
    intro y oy hy
    obtain ⟨z,hz,mz,dz⟩ := c.lift _ hy
    have o : Orbit k m E R z := fun t _ => ⟨c.nonneg _ (mz t),c.totals _ (mz t),dz t⟩
    have eq : y d = z d := by
      by_contra no
      obtain ⟨δ,pos,f⟩ := o.follow hd (dist_pos.mpr no)
      exact (lt_irrefl _) (f y oy (by simpa [hz] using pos))
    rw [eq]
    exact mz d
  obtain ⟨T,sub,min⟩ := step_minimal cs
  obtain ⟨x,hx⟩ := min.1.2.1
  obtain ⟨z,hz,mz,dz⟩ := c.lift _ (sub hx)
  refine ⟨z,mz,dz,?_⟩
  have o : Orbit k m E R z := fun t _ => ⟨c.nonneg _ (mz t),c.totals _ (mz t),dz t⟩
  let f := fun n : ℕ => z (n*d)
  have all (n : ℕ) : f n ∈ T := by
    induction n with
    | zero => simpa [f,hz] using hx
    | succ n ih =>
      have a := min.1.2.2 _ (o.shift (mul_nonneg (Nat.cast_nonneg n) hd)) (by simpa [f] using ih)
      simpa [f,add_mul,add_comm] using a
  let K := {w | MapClusterPt w atTop f}
  have compact := min.1.1
  have kt : K ⊆ T := fun _ hw => compact.isClosed.mem_of_mapClusterPt hw (Eventually.of_forall all)
  obtain ⟨w,_,hw⟩ := compact.exists_mapClusterPt_of_frequently (show ∀ᶠ n in atTop, f n ∈ T from Eventually.of_forall all).frequently
  have ck : ClosedStep k m E R d K := by
    refine ⟨compact.of_isClosed_subset isClosed_setOfPred_clusterPt kt,⟨w,hw⟩,?_⟩
    intro y oy hy
    change MapClusterPt (y 0) atTop f at hy
    change MapClusterPt (y d) atTop f
    apply mapClusterPt_iff_frequently.mpr
    intro V hv
    obtain ⟨ε,he,ball⟩ := Metric.mem_nhds_iff.mp hv
    obtain ⟨δ,pos,near⟩ := oy.follow hd he
    apply frequently_atTop.mpr
    intro N
    obtain ⟨n,le,close⟩ := frequently_atTop.mp (hy.frequently (Metric.ball_mem_nhds _ pos)) N
    refine ⟨n+1,le.trans (Nat.le_succ _),ball ?_⟩
    have a := near _ (o.shift (mul_nonneg (Nat.cast_nonneg n) hd)) (by simpa [f] using close)
    simpa [f,add_mul,add_comm] using a
  exact min.2 ck kt (hz.symm ▸ hx)

#print axioms sampled_recurrence
end
end GlobalEnvZ.Area
