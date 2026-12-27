import NetJointStockScale
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace JointStock

open Critical Critical.Cut WeakCapture
variable {b g d f l : ℝ}

theorem rate_eq (v : ℝ) : rate (Function.update k 5 v) = rate k := by
  simp [rate,floor,loss,lowRate,price,ceiling,Cut.factor,Sensor.ratio,Critical.β,
    Growth.Y,envzACRValue,Cut.limit,slopeBound,fraction,load,Function.update]

theorem axes (hk : ∀ i, 0 < k i) :
    ∃ r : ℝ, 0 < r ∧ ∀ v E R m : ℝ, 0 < v → 0 < E → 0 < R → 0 ≤ m →
      (m = 0 → Growth.Y (Function.update k 5 v) < R) → min E R < r →
      ClassGlobal (Function.update k 5 v) m E R := by
  obtain ⟨a,pa,h⟩ := Filters.either_axis hk
  obtain ⟨u,pu,c⟩ := Copy.Center.uniform_sensor hk
  refine ⟨min a (min u (Growth.Y k)),lt_min pa (lt_min pu (Growth.Y_pos hk)),?_⟩
  intro v E R m pv pe pr pm hy sm
  obtain ⟨s,t⟩ := lt_min_iff.mp sm
  rcases pm.eq_or_lt with e|e
  · subst m
    have eq : Growth.Y (Function.update k 5 v) = Growth.Y k := by
      simp [Growth.Y,envzACRValue,Function.update]
    have y := hy rfl
    rw [eq] at y
    apply c v E R 0 pv pe _ pr le_rfl hy
    exact (min_lt_iff.mp t).elim (fun j => j.trans_le (min_le_left _ _))
      (fun j => False.elim ((not_lt.mpr y.le) (j.trans_le (min_le_right _ _))))
  obtain ⟨x,hx,tx,att,un,st⟩ := h v E R m pv pe pr s e
  refine ⟨x,hx,tx,fun y a => att y a.1,?_,?_⟩
  · exact fun A ca ha => un A ca (fun z hz => (ha z hz).1)
  intro ε pε
  obtain ⟨r,p,h'⟩ := st ε pε
  exact ⟨r,p,fun y hy _ => h' y hy⟩

#print axioms rate_eq
#print axioms axes
end JointStock
end
end GlobalEnvZ.Crossing.Net
