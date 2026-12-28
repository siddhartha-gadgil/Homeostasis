import NetSlowCoreBoundaryAreaLevel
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

def certificate (k : Nine.Rates) (m E R ε : ℝ) (W : Pair → ℝ) (i : Fin 8) (r : ℝ) :=
  AreaTest k m E R W ∧ quadratic W ∧ ContDiff ℝ 1 W ∧
  ∀ u ∈ liftSet k m E R (pool E R), ε ≤ speed k m E R u →
    0 < W u ∧ fderiv ℝ W u (areaField k m E R u) ≤ 0 ∧
      (fderiv ℝ W u (areaField k m E R u) = 0 → u.1 i = r)

theorem area_safe (hc : IsCompact D) (hv : ∀ q ∈ D, legal q) :
    ∃ ε > (0:ℝ), ∀ {k : Nine.Rates} {m E R : ℝ} {W : Pair → ℝ} {i : Fin 8} {r : ℝ},
      (k,m,E,R) ∈ D → certificate k m E R ε W i r → safe (k,m,E,R) := by
  obtain ⟨ε,pe,fl⟩ := edge_floor hc hv
  refine ⟨ε,pe,?_⟩
  rintro k m E R W i r hd ⟨a,b,d,t⟩
  by_contra bad
  obtain ⟨p,z,fail⟩ := failure_iff.mp bad
  obtain ⟨S,H,μ,law⟩ := necessary_moments fail
  have c := H.minimal.1.1
  have test (u : Pair) (hu : u ∈ liftSet k m E R S) :=
    t u ⟨⟨c.nonneg _ hu.1,c.totals _ hu.1⟩,hu.2⟩ (fl hd fail H _ hu.1)
  obtain ⟨u,hu,e,n⟩ := area_level fail H law a b d (fun u h => (test u h).1)
    (fun u h => (test u h).2.1) i r
  exact n ((test u hu).2.2 e)

theorem moving_safe {W : Pair → ℝ} {i : Fin 8} {r : ℝ} (par : legal (k,m,E,R))
    (a : AreaTest k m E R W) (b : quadratic W) (d : ContDiff ℝ 1 W)
    (test : ∀ u ∈ liftSet k m E R (pool E R), velocity k m E R u.1 ≠ 0 →
      0 < W u ∧ fderiv ℝ W u (areaField k m E R u) ≤ 0 ∧
        (fderiv ℝ W u (areaField k m E R u) = 0 → u.1 i = r)) :
    safe (k,m,E,R) := by
  obtain ⟨ε,pe,t⟩ := area_safe (D := {(k,m,E,R)}) isCompact_singleton (by simpa using par)
  apply t (W := W) (i := i) (r := r) (mem_singleton _)
  refine ⟨a,b,d,fun u hu h => test u hu ?_⟩
  intro z
  exact pe.not_ge (by simpa [speed,z,size] using h)

end Rim
#print axioms Rim.area_safe
#print axioms Rim.moving_safe
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
