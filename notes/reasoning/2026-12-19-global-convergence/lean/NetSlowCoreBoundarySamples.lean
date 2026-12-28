import NetSlowCoreBoundaryPaths
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

variable {K : Set Point}

theorem samples (hc : IsCompact K) (G : Point → ℝ) (cg : Continuous G)
    (hit : ∀ f ∈ paths K, ∃ t ≥ (0:ℝ), 0 < G (f t)) :
    ∃ T : Finset ℝ, (∀ t ∈ T, 0 ≤ t) ∧ ∃ ε > (0:ℝ),
      ∀ f ∈ paths K, ∃ t ∈ T, ε < G (f t) := by
  classical
  choose t tn pos using hit
  let time := fun f : ↥(paths K) => t f f.property
  let val := fun f : ↥(paths K) => G (f.val (time f))/2
  let V := fun f (hf : f ∈ paths K) => {g : C(ℝ, Point) | val ⟨f,hf⟩ < G (g (t f hf))}
  have vh (f) (hf : f ∈ paths K) : V f hf ∈ 𝓝 f :=
    (cg.comp (continuous_eval_const (t f hf))).continuousAt.preimage_mem_nhds
      (lt_mem_nhds (half_lt_self (pos f hf)))
  obtain ⟨I,cover⟩ := (paths_compact hc).elim_nhds_subcover' V vh
  obtain ⟨ε,pe,b⟩ : ∃ ε > (0:ℝ), ∀ f ∈ I, ε ≤ val f := by
    by_cases h : I.Nonempty
    · obtain ⟨x,hx,mx⟩ := Finset.exists_min_image I val h
      exact ⟨val x,half_pos (pos x x.property),mx⟩
    exact ⟨1,one_pos,fun f hf => (h ⟨f,hf⟩).elim⟩
  refine ⟨I.image time,?_,ε,pe,?_⟩
  · intro u hu
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hu
    exact tn f f.property
  intro f hf
  obtain ⟨g,hg⟩ := mem_iUnion.mp (cover hf)
  obtain ⟨i,hi⟩ := mem_iUnion.mp hg
  exact ⟨time g,Finset.mem_image_of_mem _ i,(b g i).trans_lt hi⟩

#print axioms samples
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
