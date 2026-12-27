import NetProfile
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Profile

def sample : Species := ![1,2,5,10,597,3,199,1]
def weights : Weights := ⟨24000,88,39⟩

set_option maxHeartbeats 5000000 in
theorem corners : test sample 800 40 weights := by
  intro o ho l hl d hd z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ho hl hd hz
  rcases ho with rfl|rfl <;> rcases hl with rfl|rfl <;> rcases hd with rfl|rfl <;>
    rcases hz with rfl|rfl|rfl <;>
    norm_num [check,Pivots,delivery,supply,sample,weights]

#print axioms corners
end Profile
end
end GlobalEnvZ.Crossing.Net
