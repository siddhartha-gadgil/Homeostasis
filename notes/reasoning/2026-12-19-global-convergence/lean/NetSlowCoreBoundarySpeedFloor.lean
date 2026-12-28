import NetSlowCoreBoundaryAreaFormula
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
variable {D : Set Robust.Params}

theorem edge_floor (hc : IsCompact D) (hv : ∀ q ∈ D, legal q) :
    ∃ ε > (0:ℝ), ∀ {k : Nine.Rates} {m E R : ℝ} {p : Species}
      {z : ℝ → Species} {S : Set Species}, (k,m,E,R) ∈ D → Failure k m E R p z →
      Edge k m E R p S → ∀ x ∈ S, ε ≤ size (velocity k m E R x) := by
  have cv : Continuous (fun y : Point => size (field y)) := by
    have c := field_cont
    unfold size
    fun_prop
  have nz (y : Point) (hy : y ∈ bundle D) : 0 < size (field y) := by
    rcases y with ⟨⟨k,m,E,R,p⟩,x⟩
    obtain ⟨st,hk,hm,he,hp,tp,hw,ne⟩ := bundle_valid hc hv _ _ hy
    have hr : 0 < R := by
      have t : p 4 + p 5 + p 6 + p 7 = R := congrFun tp 1
      change Growth.PositiveSteady k m E R p at hp
      linarith only [t,hp.1 4,hp.1 5,hp.1 6,hp.1 7]
    apply size_pos
    intro v
    rcases Eight.at_rest hk hm he hr hp tp st v with e|⟨e,xz⟩
    · exact ne e.symm
    have h : 0 < Critical.W k x := hw e
    change x = corner E R at xz
    rw [xz] at h
    simp [Critical.W,corner] at h
  obtain ⟨ε,pe,b⟩ : ∃ ε > (0:ℝ), ∀ y ∈ bundle D, ε ≤ size (field y) := by
    by_cases n : (bundle D).Nonempty
    · obtain ⟨y,hy,l⟩ := (bundle_compact hc).exists_isMinOn n cv.continuousOn
      exact ⟨_,nz y hy,fun _ h => l h⟩
    exact ⟨1,one_pos,fun y hy => (n ⟨y,hy⟩).elim⟩
  refine ⟨ε,pe,?_⟩
  intro k m E R p z S hd fail H x hx
  obtain ⟨hk,hm,he,_⟩ := fail.par
  have u := H.minimal.1.1
  apply b ((k,m,E,R,p),x)
  refine ⟨(((k,m,E,R),p),x),subset_closure ⟨hd,?_⟩,rfl⟩
  exact ⟨fail.unsafe,⟨fun i => (fail.pos.1 i).le,fail.total⟩,funext fail.pos.2,
    floor_ref hk he hm fail.pos fail.total,⟨u.nonneg x hx,u.totals x hx⟩,
    barrier hk hm he u H.stock x hx,_,u,H.out,hx⟩

end Rim
#print axioms Rim.edge_floor
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
