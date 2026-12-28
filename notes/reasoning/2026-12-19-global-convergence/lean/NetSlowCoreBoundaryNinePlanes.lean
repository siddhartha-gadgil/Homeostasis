import NetSlowCoreBoundaryGramTriangle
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

theorem nine_planes (par : legal (k,m,E,R)) (pos : coercive P)
    (test : ∀ a ∈ tips E, ∀ b ∈ tips R,
      donor a.1 a.2 + substrate b.1 b.2 ∈ regionP P k m) : safe (k,m,E,R) := by
  apply gram_safe P par pos
  intro u hu n
  have l := nine_cover (region_convex P k m) par.2.2.1 par.2.2.2 test hu.1
  unfold regionP at l
  simp only [mem_ofPred_eq,same_jacobian] at l
  exact l _ ⟨by simp [Projection.velocity_mass,hu.1.2],n⟩

theorem local_area (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hp : Growth.PositiveSteady k m E R p) :
    ∃ M : Robust.Form, coercive M ∧ ∃ δ > (0:ℝ), ∀ u ∈ liftSet k m E R (pool E R),
      dist (reactants u.1) (reactants p) < δ → velocity k m E R u.1 ≠ 0 →
      0 < areaWeight M k m E R u ∧
        fderiv ℝ (areaWeight M k m E R) u (areaField k m E R u) < 0 := by
  obtain ⟨M,pos,δ,pd,t⟩ := local_reactants hk hm hp
  refine ⟨M,pos,δ,pd,fun u hu near n => gram_drop M pos hu n ?_⟩
  exact t (k,m,E,R) u.1 (by simpa using pd) near

end Rim
#print axioms Rim.local_area
#print axioms Rim.nine_planes
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
