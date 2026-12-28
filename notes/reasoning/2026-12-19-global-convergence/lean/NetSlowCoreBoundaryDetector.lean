import NetSlowCoreBoundaryFamily
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

def reads (k : Nine.Rates) (p : Species) (z : ℝ → Species)
    (T : Finset ℝ) (ε b s : ℝ) :=
  (∃ t ∈ T, ε < Crossing.signal k p s (z (b+t))) ∧
  (∃ t ∈ T, ε < s*(z (b+t) 6-p 6))

theorem closed_samples (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hy : Growth.Y k < R)
    (hp : Growth.PositiveSteady k 0 E R p) (tp : envzCons p = ![E,R]) (hs : s ≠ 0) :
    ∃ T : Finset ℝ, (∀ t ∈ T, 0 ≤ t) ∧ ∃ ε > (0:ℝ),
      ∀ z, Orbit k 0 E R z → z 0 ≠ Critical.corner E R →
        ¬Tendsto z atTop (𝓝 p) → ∀ᶠ b in atTop, reads k p z T ε b s := by
  classical
  obtain ⟨K,hc,hv,zero,inc⟩ := closed_gap hk he hr hy hp tp
  obtain ⟨A,na,e,pe,j⟩ := late_joint hc hv hs
  obtain ⟨B,nb,d,pd,o⟩ := late_output hc hv zero hs
  refine ⟨A ∪ B,fun t ht => (Finset.mem_union.mp ht).elim (na t) (nb t),
    min e d,lt_min pe pd,?_⟩
  intro z h st bad
  have r : Flat.Run k 0 E R z := ⟨fun t ht => (h t ht).1,fun t ht => (h t ht).2.2⟩
  have sub := inc z h st bad
  filter_upwards [j le_rfl r sub,o r sub] with b jb ob
  obtain ⟨u,hu,a⟩ := jb
  obtain ⟨v,hv,c⟩ := ob
  exact ⟨⟨u,Finset.mem_union_left _ hu,(min_le_left _ _).trans_lt a⟩,
    ⟨v,Finset.mem_union_right _ hv,(min_le_right _ _).trans_lt c⟩⟩

theorem closed_detector (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hy : Growth.Y k < R)
    (hp : Growth.PositiveSteady k 0 E R p) (tp : envzCons p = ![E,R]) :
    ∃ T : Finset ℝ, (∀ t ∈ T, 0 ≤ t) ∧ ∃ ε > (0:ℝ),
      ∀ z, Orbit k 0 E R z → z 0 ≠ Critical.corner E R →
        ¬Tendsto z atTop (𝓝 p) →
        ∀ᶠ b in atTop, reads k p z T ε b 1 ∧ reads k p z T ε b (-1) := by
  classical
  obtain ⟨A,na,e,pe,j⟩ := closed_samples hk he hr hy hp tp one_ne_zero
  obtain ⟨B,nb,d,pd,o⟩ := closed_samples hk he hr hy hp tp (s := -1) (by norm_num)
  refine ⟨A ∪ B,fun t ht => (Finset.mem_union.mp ht).elim (na t) (nb t),
    min e d,lt_min pe pd,?_⟩
  intro z h st bad
  filter_upwards [j z h st bad,o z h st bad] with b jb ob
  obtain ⟨⟨u,hu,a⟩,⟨v,hv,c⟩⟩ := jb
  obtain ⟨⟨w,hw,g⟩,⟨l,hl,f⟩⟩ := ob
  exact ⟨⟨⟨u,Finset.mem_union_left _ hu,(min_le_left _ _).trans_lt a⟩,
    ⟨v,Finset.mem_union_left _ hv,(min_le_left _ _).trans_lt c⟩⟩,
    ⟨⟨w,Finset.mem_union_right _ hw,(min_le_right _ _).trans_lt g⟩,
    ⟨l,Finset.mem_union_right _ hl,(min_le_right _ _).trans_lt f⟩⟩⟩

#print axioms closed_samples
#print axioms closed_detector
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
