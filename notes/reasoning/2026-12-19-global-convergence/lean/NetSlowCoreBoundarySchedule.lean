import NetSlowCoreBoundaryOrbit
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Critical Sensor
variable {D : Set Robust.Params} {z : ℝ → Species}

theorem Failure.mem (h : Failure k m E R p z) (hd : (k,m,E,R) ∈ D)
    (x : Species) (hx : MapClusterPt x atTop z) :
    ((k,m,E,R,p),x) ∈ bundle D := by
  obtain ⟨u,out,hw⟩ := h.limit_core
  obtain ⟨hk,hm,he,_⟩ := h.par
  refine ⟨(((k,m,E,R),p),x),subset_closure ⟨hd,?_⟩,rfl⟩
  exact ⟨h.unsafe,⟨fun i => (h.pos.1 i).le,h.total⟩,funext h.pos.2,
    floor_ref hk he hm h.pos h.total,⟨u.nonneg x hx,u.totals x hx⟩,
    barrier hk hm he u hw x hx,_,u,out,hx⟩

def excursions (k : Nine.Rates) (m : ℝ) (p : Species) (z : ℝ → Species)
    (T : Finset ℝ) (ε b s : ℝ) :=
  (∃ t ∈ T, ε < Crossing.signal k p s (z (b+t))) ∧
  (m = 0 → ∃ t ∈ T, ε < s*(z (b+t) 6-p 6))

theorem excursions.mono {T U : Finset ℝ} {ε d b : ℝ} (sub : T ⊆ U) (le : d ≤ ε)
    (h : excursions k m p z T ε b s) : excursions k m p z U d b s := by
  obtain ⟨⟨t,ht,a⟩,f⟩ := h
  refine ⟨⟨t,sub ht,le.trans_lt a⟩,?_⟩
  intro e
  obtain ⟨u,hu,c⟩ := f e
  exact ⟨u,sub hu,le.trans_lt c⟩

theorem schedule (hc : IsCompact D) (hv : ∀ q ∈ D, legal q) (hs : s ≠ 0) :
    ∃ T : Finset ℝ, (∀ t ∈ T, 0 ≤ t) ∧ ∃ ε > (0:ℝ),
      ∀ {k : Nine.Rates} {m E R : ℝ} {p : Species} {z : ℝ → Species},
        (k,m,E,R) ∈ D → Failure k m E R p z →
        ∀ᶠ b in atTop, excursions k m p z T ε b s := by
  classical
  have c := bundle_compact hc
  have v := bundle_valid hc hv
  let B := bundle D ∩ {a : Point | a.1.2.1 = 0}
  have cb : IsCompact B := c.inter_right (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨A,na,e,pe,j⟩ := late_joint c v hs
  obtain ⟨F,nf,d,pd,o⟩ := late_output cb (fun q x h => v q x h.1) (fun _ h => h.2) hs
  refine ⟨A ∪ F,fun t ht => (Finset.mem_union.mp ht).elim (na t) (nf t),
    min e d,lt_min pe pd,?_⟩
  intro k m E R p z hd h
  have out : ∀ᶠ b in atTop, m = 0 → ∃ t ∈ F, d < s*(z (b+t) 6-p 6) := by
    by_cases a : m = 0
    · subst m
      filter_upwards [o (p := p) h.run (fun x hx => ⟨h.mem hd x hx,rfl⟩)] with b hb _
      exact hb
    exact Eventually.of_forall fun _ e => (a e).elim
  filter_upwards [j h.par.2.1 h.run (h.mem hd),out] with b jb ob
  obtain ⟨t,ht,a⟩ := jb
  refine ⟨⟨t,Finset.mem_union_left _ ht,(min_le_left _ _).trans_lt a⟩,?_⟩
  intro eq
  obtain ⟨u,hu,g⟩ := ob eq
  exact ⟨u,Finset.mem_union_right _ hu,(min_le_right _ _).trans_lt g⟩

#print axioms Failure.mem
#print axioms schedule
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
