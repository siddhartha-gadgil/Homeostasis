import NetSlowCoreBoundaryGramLocal
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
open LeanTheory.CRN Matrix Growth.Jacobian
variable (P : Robust.Form)

def reactants (x : Species) : Species := ![x 0,0,0,x 3,x 4,0,x 6,0]

theorem same_jacobian (k : Nine.Rates) (m : ℝ) (x : Species) :
    full k m (reactants x) = full k m x := by
  simp [full,envz_jacobian,reactants]

theorem local_reactants (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hp : Growth.PositiveSteady k m E R p) :
    ∃ P : Robust.Form, coercive P ∧ ∃ δ > (0:ℝ),
      ∀ (b : Robust.Params) (x : Species), dist b (k,m,E,R) < δ →
        dist (reactants x) (reactants p) < δ →
        ∀ f, tangent f → Planes P (full b.1 b.2.1 x) f := by
  obtain ⟨M,pos,h⟩ := local_planes hk hm hp
  rw [← same_jacobian k m p] at h
  obtain ⟨δ,pd,l⟩ := Metric.eventually_nhds_iff.mp
    ((matrix_cont.continuousAt (x := (((k,m,E,R) : Robust.Params),reactants p))).eventually h)
  refine ⟨M,pos,δ,pd,?_⟩
  intro b x hb hx
  have a := l (y := (b,reactants x)) (by rw [Prod.dist_eq]; exact max_lt hb hx)
  change ∀ f, tangent f → Planes M (full b.1 b.2.1 (reactants x)) f at a
  rw [same_jacobian] at a
  exact a

theorem gram_drop (pos : coercive P) {u : Pair}
    (hu : u ∈ liftSet k m E R (pool E R)) (n : velocity k m E R u.1 ≠ 0)
    (h : ∀ f, tangent f → Planes P (full k m u.1) f) :
    0 < areaWeight P k m E R u ∧
      fderiv ℝ (areaWeight P k m E R) u (areaField k m E R u) < 0 :=
  gram_test P pos hu n (h _ ⟨by simp [Projection.velocity_mass,hu.1.2],n⟩)

end Rim
#print axioms Rim.local_reactants
#print axioms Rim.gram_drop
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
