import NetProfileExample
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Profile

variable {α : Type*} [TopologicalSpace α] {x₀ : α}

theorem open_pivots {h x c u y l d n q f : α → ℝ}
    (ch : ContinuousAt h x₀) (cx : ContinuousAt x x₀)
    (cc : ContinuousAt c x₀) (cu : ContinuousAt u x₀)
    (cy : ContinuousAt y x₀) (cl : ContinuousAt l x₀)
    (cd : ContinuousAt d x₀) (cn : ContinuousAt n x₀)
    (cq : ContinuousAt q x₀) (cf : ContinuousAt f x₀)
    (good : Pivots (h x₀) (x x₀) (c x₀) (u x₀) (y x₀-1) (l x₀) (d x₀) (n x₀) (q x₀) (f x₀)) :
    ∀ᶠ z in 𝓝 x₀, Pivots (h z) (x z) (c z) (u z) (y z) (l z) (d z) (n z) (q z) (f z) := by
  let X := fun z => x z-1/(4*h z)*(l z)^2
  let U := fun z => u z-1/(4*c z)*(q z)^2
  let Y := fun z => y z-1/(4*X z)*(d z)^2-1/(4*c z)*(n z)^2-
    1/(4*U z)*(f z+2*(1/(4*c z))*n z*q z)^2
  obtain ⟨ph,px,pc,pu,py⟩ := good
  change 0 < X x₀ at px
  change 0 < U x₀ at pu
  have hy : 0 < Y x₀ := by unfold Y X U; linarith only [py]
  have Xc : ContinuousAt X x₀ := by unfold X; fun_prop (disch := positivity)
  have Uc : ContinuousAt U x₀ := by unfold U; fun_prop (disch := positivity)
  have Yc : ContinuousAt Y x₀ := by unfold Y; fun_prop (disch := positivity)
  filter_upwards [ch.eventually (lt_mem_nhds ph),Xc.eventually (lt_mem_nhds px),
    cc.eventually (lt_mem_nhds pc),Uc.eventually (lt_mem_nhds pu),
    Yc.eventually (lt_mem_nhds hy)] with z a b t w v
  exact ⟨a,b,t,w,le_of_lt v⟩

#print axioms open_pivots
end Profile
end
end GlobalEnvZ.Crossing.Net
