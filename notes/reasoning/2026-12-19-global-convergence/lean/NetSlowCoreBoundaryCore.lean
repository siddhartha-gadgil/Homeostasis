import NetSlowCoreBoundaryJoint
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

theorem support_of_core (h : Critical.Core k m E R S) (ne : S.Nonempty) :
    Support k m E R S := by
  refine ⟨h.compact,ne,h.nonneg,h.totals,?_⟩
  intro x hx
  obtain ⟨z,e,u,d⟩ := h.lift x hx
  exact ⟨z,e,by simpa only [e] using d 0,Eventually.of_forall u⟩

theorem core_joint (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hp : Growth.PositiveSteady k m E R p) (tp : envzCons p = ![E,R])
    (h : Critical.Core k m E R S) (ne : S.Nonempty)
    (hw : m = 0 → ∀ x ∈ S, 0 < Critical.W k x)
    (out : p ∉ S) (hs : s ≠ 0) : ∃ x ∈ S, 0 < Crossing.signal k p s x := by
  rcases hm.eq_or_lt with e|m₁
  · subst m
    exact joint hk le_rfl he tp (fun x hx => Critical.Core.adp hk he h x hx (hw rfl x hx))
      hp (support_of_core h ne) hs out
  exact Crossing.joint hk m₁ he hp (support_of_core h ne) hs out

#print axioms core_joint
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
