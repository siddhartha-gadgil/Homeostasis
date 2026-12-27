import NetCoupledTube
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Coupled

namespace Wide
open Profile

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem cont (l m o D I N r y b : ℝ) (v : Vec) :
    ContinuousAt (fun x : Species × Vec => augmented l m o D I N r y b x.1 x.2) (sample,v) := by
  have c : ContinuousAt (fun x : Species × Vec =>
      flow x.1 l m o D I N (r*amount x.1) (y*amount x.1) x.2) (sample,v) := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> simp [flow,amount] <;> fun_prop (disch := norm_num [sample])
  generalize eq : (fun x : Species × Vec =>
      flow x.1 l m o D I N (r*amount x.1) (y*amount x.1) x.2) = F at c
  have e (x : Species × Vec) :
      flow x.1 l m o D I N (r*amount x.1) (y*amount x.1) x.2 = F x := congrFun eq x
  simp only [augmented,cost,e,bill,work]
  have fc (i : Fin 6) : ContinuousAt (fun x => F x i) (sample,v) := continuousAt_pi.mp c i
  have cg : ContinuousAt (fun x : Species × Vec => (tune x.1 l).g) (sample,v) := by
    simp [tune,fit,nullDir,left,amount,X,Y,U]
    fun_prop (disch := norm_num [sample])
  have ch : ContinuousAt (fun x : Species × Vec => (tune x.1 l).h) (sample,v) := by
    simp [tune,fit,nullDir,left,amount,X,Y,U]
    fun_prop (disch := norm_num [sample])
  have ci : ContinuousAt (fun x : Species × Vec => (tune x.1 l).i) (sample,v) := by
    simp [tune,fit,nullDir,left,amount,X,Y,U]
    fun_prop (disch := norm_num [sample])
  have cj : ContinuousAt (fun x : Species × Vec => (tune x.1 l).j) (sample,v) := by
    simp [tune,fit,nullDir,left,amount,X,Y,U]
    fun_prop (disch := norm_num [sample])
  have cw : ContinuousAt (fun x : Species × Vec => (tune x.1 l).w) (sample,v) := by
    simp [tune,fit,nullDir,left,amount,X,Y,U]
    fun_prop (disch := norm_num [sample])
  simp only [tune,fit] at cg ch ci cj cw ⊢
  fun_prop (disch := norm_num [sample])

#print axioms cont
end Wide
end Coupled
end
end GlobalEnvZ.Crossing.Net
