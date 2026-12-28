import NetSlowCoreBoundarySpeedTest
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory

theorem adjusted_safe (par : legal (k,m,E,R)) (P : Pair → ℝ) (cp : ContDiff ℝ 1 P)
    (c : ℝ) (i : Fin 8) (r : ℝ)
    (test : ∀ u ∈ liftSet k m E R (pool E R), velocity k m E R u.1 ≠ 0 →
      defect k m E R P u + c * longitudinal k m E R u.1 ≤ 0 ∧
      (defect k m E R P u + c * longitudinal k m E R u.1 = 0 → u.1 i = r)) :
    safe (k,m,E,R) := by
  by_contra bad
  obtain ⟨p,z,fail⟩ := failure_iff.mp bad
  obtain ⟨S,H,μ,law⟩ := necessary_moments fail
  obtain ⟨δ,pd,g⟩ := uniform_gap (D := {(k,m,E,R)}) isCompact_singleton (by simpa using par)
  obtain ⟨Q,cq,e⟩ := adjust H P cp c
  have n (u) (hu : u ∈ liftSet k m E R S) :
      defect k m E R Q u ≤ 0 ∧ (defect k m E R Q u = 0 → u.1 i = r) := by
    rw [e u hu]
    exact test u ⟨⟨H.minimal.1.1.nonneg _ hu.1,H.minimal.1.1.totals _ hu.1⟩,hu.2⟩
      (H.nonzero _ hu.1)
  obtain ⟨u,hu,a,ne⟩ := equality_level H law pd (g (mem_singleton _) fail H law)
    Q cq (fun u hu => (n u hu).1) i r
  exact ne ((n u hu).2 a)

theorem euclidean_safe (par : legal (k,m,E,R))
    (test : ∀ u ∈ liftSet k m E R (pool E R), velocity k m E R u.1 ≠ 0 →
      speed k m E R u * instant k m E R u + longitudinal k m E R u.1 < 0) :
    safe (k,m,E,R) := by
  apply adjusted_safe par (fun _ => 0) contDiff_const 1 6 0
  intro u hu n
  simpa [defect] using And.intro (test u hu n).le
    (show speed k m E R u * instant k m E R u + longitudinal k m E R u.1 = 0 → u.1 6 = 0
      from fun e => ((test u hu n).ne e).elim)

end Rim
#print axioms Rim.adjusted_safe
#print axioms Rim.euclidean_safe
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
