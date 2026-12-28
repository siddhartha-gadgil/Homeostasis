import NetSlowCoreBoundaryTail
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open LeanTheory.LimitPaths
variable {z : ℝ → Species} {K : Set Point}

theorem late (hm : 0 ≤ m) (h : Flat.Run k m E R z)
    (inc : ∀ x, MapClusterPt x atTop z → ((k,m,E,R,p),x) ∈ K)
    (G : Species → ℝ) (cg : Continuous G) {T : Finset ℝ} (nt : ∀ t ∈ T, 0 ≤ t)
    {ε : ℝ} (test : ∀ f ∈ paths K, (∀ u, (f u).1 = (k,m,E,R,p)) →
      ∃ t ∈ T, ε < G (f t).2) :
    ∀ᶠ b in atTop, ∃ t ∈ T, ε < G (z (b+t)) := by
  obtain ⟨f,eq,⟨A,ca,ha⟩,lim⟩ := tail hm h
  let B := {g : C(ℝ, Species) | ∀ t ∈ T, G (g t) ≤ ε}
  have cb : IsClosed B := by
    unfold B
    simp only [ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_le (cg.comp (continuous_eval_const t)) continuous_const
  by_contra bad
  obtain ⟨b,hb⟩ := eventually_atTop.mp eq
  have freq : ∃ᶠ u in atTop, shift u f ∈ A ∩ B := by
    have no : ∃ᶠ u in atTop, ¬ ∃ t ∈ T, ε < G (z (u+t)) := not_eventually.mp bad
    apply (no.and_eventually (eventually_ge_atTop b)).mono
    rintro u ⟨miss,hu⟩
    refine ⟨ha u,fun t ht => ?_⟩
    change G (f (u+t)) ≤ ε
    rw [hb _ (hu.trans (le_add_of_nonneg_right (nt t ht)))]
    exact le_of_not_gt fun a => miss ⟨t,ht,a⟩
  obtain ⟨g,hg,cl⟩ := (ca.inter_right cb).exists_mapClusterPt_of_frequently freq
  let w : C(ℝ,Point) := ⟨fun u => ((k,m,E,R,p),g u),continuous_const.prodMk g.continuous⟩
  have hw : w ∈ paths K := fun t =>
    ⟨inc _ (lim ⟨g,cl⟩ t).1,rfl,(lim ⟨g,cl⟩ t).2⟩
  obtain ⟨t,ht,lt⟩ := test w hw (fun _ => rfl)
  exact lt.not_ge (hg.2 t ht)

#print axioms late
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
