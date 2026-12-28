import NetSlowCoreBoundaryGap
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

variable {K : Set Point}

theorem late_joint (hc : IsCompact K) (hv : ∀ q x, (q,x) ∈ K → valid q x)
    (hs : s ≠ 0) :
    ∃ T : Finset ℝ, (∀ t ∈ T, 0 ≤ t) ∧ ∃ ε > (0:ℝ),
      ∀ {k : Nine.Rates} {m E R : ℝ} {p : Species} {z : ℝ → Species},
      0 ≤ m → Flat.Run k m E R z →
      (∀ x, MapClusterPt x atTop z → ((k,m,E,R,p),x) ∈ K) →
      ∀ᶠ b in atTop, ∃ t ∈ T, ε < Crossing.signal k p s (z (b+t)) := by
  obtain ⟨T,nt,e,pe,test⟩ := uniform_joint hc hv hs
  refine ⟨T,nt,e,pe,?_⟩
  intro k m E R p z hm h inc
  apply late hm h inc _ Crossing.cont nt
  intro f hf eq
  obtain ⟨t,ht,a⟩ := test f hf
  rw [eq t] at a
  exact ⟨t,ht,a⟩

theorem late_output (hc : IsCompact K) (hv : ∀ q x, (q,x) ∈ K → valid q x)
    (zero : ∀ a ∈ K, a.1.2.1 = 0) (hs : s ≠ 0) :
    ∃ T : Finset ℝ, (∀ t ∈ T, 0 ≤ t) ∧ ∃ ε > (0:ℝ),
      ∀ {k : Nine.Rates} {E R : ℝ} {p : Species} {z : ℝ → Species},
      Flat.Run k 0 E R z →
      (∀ x, MapClusterPt x atTop z → ((k,0,E,R,p),x) ∈ K) →
      ∀ᶠ b in atTop, ∃ t ∈ T, ε < s*(z (b+t) 6-p 6) := by
  obtain ⟨T,nt,e,pe,test⟩ := uniform_output hc hv zero hs
  refine ⟨T,nt,e,pe,?_⟩
  intro k E R p z h inc
  apply late le_rfl h inc (fun x => s*(x 6-p 6)) (by fun_prop) nt
  intro f hf eq
  obtain ⟨t,ht,a⟩ := test f hf
  rw [eq t] at a
  exact ⟨t,ht,a⟩

#print axioms late_joint
#print axioms late_output
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
