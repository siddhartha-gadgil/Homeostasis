import NetSlowCoreBoundaryGramRank
import NetSlowCoreMobile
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

def ceilingY (k : Nine.Rates) (E : ℝ) := Growth.Y k + Cut.factor k * E

theorem core_planes (par : legal (k,m,E,R)) (pos : coercive P)
    (test : ∀ x ∈ pool E R, x 6 ≤ ceilingY k E → reactants x ∈ regionP P k m) :
    safe (k,m,E,R) := by
  by_contra bad
  obtain ⟨p,z,fail⟩ := failure_iff.mp bad
  obtain ⟨S,H,μ,law⟩ := necessary_moments fail
  have c := H.minimal.1.1
  have drop (u : Pair) (hu : u ∈ liftSet k m E R S) :
      0 < areaWeight P k m E R u ∧
        fderiv ℝ (areaWeight P k m E R) u (areaField k m E R u) < 0 := by
    have hx : u.1 ∈ pool E R := ⟨c.nonneg _ hu.1,c.totals _ hu.1⟩
    have e : u.1 0+u.1 1+u.1 2+u.1 3+u.1 5+u.1 7 = E := congrFun hx.2 0
    have t : mobile u.1 ≤ E := by
      unfold mobile
      have nn (i) : 0 ≤ u.1 i := hx.1 i
      linarith only [e,nn 3,nn 5]
    have l := test u.1 hx ((SlowCore.active par.1 par.2.2.1 par.2.1 c H.stock _ hu.1).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left t (Cut.factor_pos par.1).le)))
    unfold regionP at l
    simp only [mem_ofPred_eq,same_jacobian] at l
    exact gram_drop P pos ⟨hx,hu.2⟩ (H.nonzero _ hu.1) l
  have a := area_valid (k := k) (m := m) (E := E) (R := R) P
  obtain ⟨u,hu,e,_⟩ := area_level fail H law a.1 a.2 (area_smooth P)
    (fun u h => (drop u h).1) (fun u h => (drop u h).2.le) 6 0
  exact (drop u hu).2.ne e

end Rim
#print axioms Rim.core_planes
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
