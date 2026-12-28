import NetSlowCoreBoundaryReadout
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

variable {K : Set Point}

variable {ι : Type} [TopologicalSpace ι] {A : Set ι}

theorem difference (hc : IsCompact K) (hv : ∀ q x, (q,x) ∈ K → valid q x)
    (ca : IsCompact A) (g : ι → Species → ℝ) (cg : Continuous (Function.uncurry g))
    (v : ∀ i ∈ A, varies (g i)) :
    ∃ T : Finset ℝ, (∀ t ∈ T, 0 ≤ t) ∧ ∃ ε > (0:ℝ),
      ∀ i ∈ A, ∀ f ∈ paths K, ∃ t ∈ T, ε < dist (g i (f t).2) (g i (f 0).2) := by
  let P := A ×ˢ paths K
  let G := fun t (w : ι × C(ℝ,Point)) => dist (g w.1 (w.2 t).2) (g w.1 (w.2 0).2)
  have cont (t) : Continuous (G t) := by
    have c (u : ℝ) : Continuous (fun w : ι × C(ℝ,Point) => g w.1 (w.2 u).2) :=
      cg.comp (continuous_fst.prodMk ((continuous_eval_const u).comp continuous_snd).snd)
    exact (c t).dist (c 0)
  have hit (w) (hw : w ∈ P) : ∃ t ≥ (0:ℝ), 0 < G t w := by
    let y := g w.1 (w.2 0).2
    have c : Continuous (g w.1) := cg.comp (continuous_const.prodMk continuous_id)
    have a := hit_core hc (fun x => dist (g w.1 x.2) y) (by fun_prop)
      (fun q x h => (hv q x h).1)
    refine a ?_ w.2 hw.2
    intro q S cs inc
    obtain ⟨x,hx,n⟩ := v w.1 hw.1 q S cs (fun u hu => hv q u (inc u hu)) y
    exact ⟨x,hx,dist_pos.mpr n⟩
  classical
  choose t tn pos using hit
  let time := fun f : ↥P => t f f.property
  let val := fun f : ↥P => G (time f) f.val/2
  let V := fun f (hf : f ∈ P) => {g : ι × C(ℝ, Point) | val ⟨f,hf⟩ < G (t f hf) g}
  have vh (f) (hf : f ∈ P) : V f hf ∈ 𝓝 f :=
    (cont (t f hf)).continuousAt.preimage_mem_nhds
      (lt_mem_nhds (half_lt_self (pos f hf)))
  obtain ⟨I,cover⟩ := (ca.prod (paths_compact hc)).elim_nhds_subcover' V vh
  obtain ⟨ε,pe,b⟩ : ∃ ε > (0:ℝ), ∀ f ∈ I, ε ≤ val f := by
    by_cases h : I.Nonempty
    · obtain ⟨x,hx,mx⟩ := Finset.exists_min_image I val h
      exact ⟨val x,half_pos (pos x x.property),mx⟩
    exact ⟨1,one_pos,fun f hf => (h ⟨f,hf⟩).elim⟩
  refine ⟨I.image time,?_,ε,pe,?_⟩
  · intro u hu
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hu
    exact tn f f.property
  intro a ha f hf
  obtain ⟨g,hg⟩ := mem_iUnion.mp (cover (show (a,f) ∈ P from ⟨ha,hf⟩))
  obtain ⟨i,hi⟩ := mem_iUnion.mp hg
  exact ⟨time g,Finset.mem_image_of_mem _ i,(b g i).trans_lt hi⟩

#print axioms difference
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
