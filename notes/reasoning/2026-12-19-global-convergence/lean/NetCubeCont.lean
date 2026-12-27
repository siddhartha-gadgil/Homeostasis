import NetCubeShift
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Cube
open Coupled Coupled.Wide Profile

def augmented (l d i n m o r y b : ℝ) (p : Species) (v : Vec) :=
  loss p l d i n m o (r*amount p) (y*amount p) v + b*(v 5)^2

theorem hom (l d i n m o r y b : ℝ) (p : Species) (v : Vec) (a : ℝ) :
    augmented l d i n m o r y b p (a • v) = a^2*augmented l d i n m o r y b p v := by
  have e : motion p l d m o (r*amount p) (y*amount p) (a • v) =
      a • motion p l d m o (r*amount p) (y*amount p) v := by
    ext j; fin_cases j <;> simp [motion] <;> ring
  unfold augmented loss
  rw [e]
  generalize motion p l d m o (r*amount p) (y*amount p) v = u
  generalize weightsAt p l d i n = q
  simp [pairing,charge]
  ring

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem cont (l d i n m o r y b : ℝ) (v : Vec) :
    ContinuousAt (fun x : Species × Vec => augmented l d i n m o r y b x.1 x.2) (sample,v) := by
  have c : ContinuousAt (fun x : Species × Vec =>
      motion x.1 l d m o (r*amount x.1) (y*amount x.1) x.2) (sample,v) := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> simp [motion,amount] <;> fun_prop (disch := norm_num [sample])
  generalize eq : (fun x : Species × Vec =>
      motion x.1 l d m o (r*amount x.1) (y*amount x.1) x.2) = F at c
  have e (x : Species × Vec) :
      motion x.1 l d m o (r*amount x.1) (y*amount x.1) x.2 = F x := congrFun eq x
  simp only [augmented,loss,e,pairing]
  have fc (i : Fin 6) : ContinuousAt (fun x => F x i) (sample,v) := continuousAt_pi.mp c i
  have cg : ContinuousAt (fun x : Species × Vec => (weightsAt x.1 l d i n).g) (sample,v) := by
    simp [weightsAt,retune,nullDir,Wide.left,amount,X,Y,U]
    fun_prop (disch := norm_num [sample])
  have ch : ContinuousAt (fun x : Species × Vec => (weightsAt x.1 l d i n).h) (sample,v) := by
    simp [weightsAt,retune,nullDir,Wide.left,amount,X,Y,U]
    fun_prop (disch := norm_num [sample])
  have ci : ContinuousAt (fun x : Species × Vec => (weightsAt x.1 l d i n).i) (sample,v) := by
    simp [weightsAt,retune,nullDir,Wide.left,amount,X,Y,U]
    fun_prop (disch := norm_num [sample])
  have cj : ContinuousAt (fun x : Species × Vec => (weightsAt x.1 l d i n).j) (sample,v) := by
    simp [weightsAt,retune,nullDir,Wide.left,amount,X,Y,U]
    fun_prop (disch := norm_num [sample])
  have cw : ContinuousAt (fun x : Species × Vec => (weightsAt x.1 l d i n).w) (sample,v) := by
    simp [weightsAt,retune,nullDir,Wide.left,amount,X,Y,U]
    fun_prop (disch := norm_num [sample])
  simp [charge]
  simp only [weightsAt,retune] at cg ch ci cj cw ⊢
  fun_prop (disch := norm_num [sample])

#print axioms cont
end Cube
end
end GlobalEnvZ.Crossing.Net
