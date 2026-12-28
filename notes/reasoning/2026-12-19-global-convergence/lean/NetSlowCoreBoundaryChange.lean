import NetSlowCoreBoundaryDifference
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open LeanTheory.LimitPaths
variable {D : Set Robust.Params}

variable {ι : Type} [TopologicalSpace ι] {L : Set ι}

theorem change_test (hc : IsCompact D) (hv : ∀ q ∈ D, legal q)
    (cl : IsCompact L) (G : ι → Species → ℝ) (cg : Continuous (Function.uncurry G))
    (v : ∀ i ∈ L, varies (G i)) :
    ∃ T : Finset ℝ, (∀ t ∈ T, 0 ≤ t) ∧ ∃ ε > (0:ℝ),
      ∀ {k : Nine.Rates} {m E R : ℝ} {p : Species} {z : ℝ → Species},
        (k,m,E,R) ∈ D → Failure k m E R p z →
        ∀ᶠ b in atTop, ∀ i ∈ L, ∃ t ∈ T, ε < dist (G i (z (b+t))) (G i (z b)) := by
  obtain ⟨T,nt,ε,pe,test⟩ := difference (bundle_compact hc) (bundle_valid hc hv) cl G cg v
  refine ⟨T,nt,ε,pe,?_⟩
  intro k m E R p z hd h
  have inc := h.mem hd
  obtain ⟨f,eq,⟨A,ca,ha⟩,lim⟩ := tail h.par.2.1 h.run
  let B := {w : ι × C(ℝ,Species) | ∀ t ∈ T, dist (G w.1 (w.2 t)) (G w.1 (w.2 0)) ≤ ε}
  have cb : IsClosed B := by
    have c (t : ℝ) : Continuous (fun w : ι × C(ℝ,Species) => G w.1 (w.2 t)) :=
      cg.comp (continuous_fst.prodMk ((continuous_eval_const t).comp continuous_snd))
    unfold B
    simp only [ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_le ((c t).dist (c 0)) continuous_const
  by_contra bad
  obtain ⟨b,hb⟩ := eventually_atTop.mp eq
  have freq : ∃ᶠ u in atTop, shift u f ∈ Prod.snd '' ((L ×ˢ A) ∩ B) := by
    have no := not_eventually.mp bad
    apply (no.and_eventually (eventually_ge_atTop b)).mono
    rintro u ⟨miss,hu⟩
    push Not at miss
    obtain ⟨i,hi,fail⟩ := miss
    refine ⟨(i,shift u f),⟨⟨hi,ha u⟩,fun t ht => ?_⟩,rfl⟩
    change dist (G i (f (u+t))) (G i (f (u+0))) ≤ ε
    rw [add_zero,hb _ hu,hb _ (hu.trans (le_add_of_nonneg_right (nt t ht)))]
    exact fail t ht
  obtain ⟨_,⟨⟨i,g⟩,⟨⟨hi,_⟩,hg⟩,rfl⟩,clu⟩ :=
    (((cl.prod ca).inter_right cb).image continuous_snd).exists_mapClusterPt_of_frequently freq
  let w : C(ℝ,Point) := ⟨fun u => ((k,m,E,R,p),g u),continuous_const.prodMk g.continuous⟩
  have hw : w ∈ paths (bundle D) := fun t =>
    ⟨inc _ (lim ⟨g,clu⟩ t).1,rfl,(lim ⟨g,clu⟩ t).2⟩
  obtain ⟨t,ht,lt⟩ := test i hi w hw
  exact lt.not_ge (hg t ht)

#print axioms change_test
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
