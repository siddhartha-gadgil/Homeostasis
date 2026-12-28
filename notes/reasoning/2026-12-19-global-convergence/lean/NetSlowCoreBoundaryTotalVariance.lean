import NetSlowCoreBoundaryCompareVar
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Eight
open MeasureTheory Sensor
variable {D : Set Robust.Params} {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
  {φ : ℝ → C(pool E R,pool E R)}

theorem total_variance (hc : IsCompact D) (hv : ∀ q ∈ D, legal q) :
    ∃ K > (0:ℝ), ∀ {k : Nine.Rates} {m E R : ℝ} {μ : Measure (pool E R)}
      [IsProbabilityMeasure μ] {φ : ℝ → C(pool E R,pool E R)}, (k,m,E,R) ∈ D →
        Law k m μ φ → ∀ j, ∑ i, variance μ i ≤ K*variance μ j := by
  choose K pos bd using pair_bound hc hv
  let C := fun j => ∑ i, K i j
  have pc (j) : 0 < C j := Finset.sum_pos (fun i _ => pos i j) Finset.univ_nonempty
  obtain ⟨j,hj,mx⟩ := Finset.exists_max_image Finset.univ C Finset.univ_nonempty
  refine ⟨C j,pc j,?_⟩
  intro k m E R μ inst φ hd h r
  have q : 0 ≤ variance μ r := integral_nonneg fun _ => sq_nonneg _
  apply le_trans _ (mul_le_mul_of_nonneg_right (mx r (Finset.mem_univ _)) q)
  unfold C
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => bd i r hd h

end Eight
#print axioms Eight.total_variance
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
