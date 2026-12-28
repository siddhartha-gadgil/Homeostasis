import NetSlowCoreBoundaryWidePeak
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
namespace Wide

theorem kinetic_box (P : Robust.Form) (par : legal (k,m,E,R)) (pos : coercive P)
    {M A D Y : ℝ} (pm : 0 < M) (h4 : k 4 ≤ M) (h6 : k 6 ≤ M)
    (pd : 0 < D) (bound : k 5*E ≤ D ∨ M*E ≤ D*(R-E-ceilingY k E))
    (ha : k 8*E ≤ A) (hy : k 8*ceilingY k E ≤ Y)
    (test : ∀ x : Species, k 8*x 0 ∈ Icc 0 A → k 5*x 3 ∈ Icc 0 D →
       k 8*x 6 ∈ Icc 0 Y → 0 ≤ k 5*x 4 → x ∈ regionP P k m) :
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
    have nn (i) : 0 ≤ u.1 i := hx.1 i
    have a : u.1 0 ≤ E := by linarith only [e,nn 1,nn 2,nn 3,nn 5,nn 7]
    have n (i j) := mul_nonneg (par.1 i).le (nn j)
    have l := test u.1
      ⟨n 8 0,(mul_le_mul_of_nonneg_left a (par.1 8).le).trans ha⟩
      ⟨n 5 3,capture_bound par c H.stock hu.1 pm h4 h6 pd bound⟩
      ⟨n 8 6,(mul_le_mul_of_nonneg_left (output par c H.stock hu.1).1 (par.1 8).le).trans hy⟩
      (n 5 4)
    exact gram_drop P pos ⟨hx,hu.2⟩ (H.nonzero _ hu.1) l
  have a := area_valid (k := k) (m := m) (E := E) (R := R) P
  obtain ⟨u,hu,e,_⟩ := area_level fail H law a.1 a.2 (area_smooth P)
    (fun u h => (drop u h).1) (fun u h => (drop u h).2.le) 6 0
  exact (drop u hu).2.ne e

end Wide
end Rim
#print axioms Rim.Wide.kinetic_box
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
