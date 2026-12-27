import NetPartitionCenter
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace Partition
open Coupled Coupled.Wide Profile Cube

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4000 in
theorem fee_cont (l d i n z : ℝ) (v : Vec) :
    ContinuousAt (fun x : Species × Vec => fee x.1 l d i n z x.2) (sample,v) := by
  have cg : ContinuousAt (fun x : Species × Vec => (weightsAt x.1 l d i n).g) (sample,v) := by
    simp [weightsAt,retune,nullDir,dual,Wide.left,amount,X,Y,U]
    fun_prop (disch := norm_num [sample])
  have ch : ContinuousAt (fun x : Species × Vec => (weightsAt x.1 l d i n).h) (sample,v) := by
    simp [weightsAt,retune,nullDir,dual,Wide.left,amount,X,Y,U]
    fun_prop (disch := norm_num [sample])
  have ci : ContinuousAt (fun x : Species × Vec => (weightsAt x.1 l d i n).i) (sample,v) := by
    simp [weightsAt,retune,nullDir,dual,Wide.left,amount,X,Y,U]
    fun_prop (disch := norm_num [sample])
  have cj : ContinuousAt (fun x : Species × Vec => (weightsAt x.1 l d i n).j) (sample,v) := by
    simp [weightsAt,retune,nullDir,dual,Wide.left,amount,X,Y,U]
    fun_prop (disch := norm_num [sample])
  have cw : ContinuousAt (fun x : Species × Vec => (weightsAt x.1 l d i n).w) (sample,v) := by
    simp [weightsAt,retune,nullDir,dual,Wide.left,amount,X,Y,U]
    fun_prop (disch := norm_num [sample])
  have c : ContinuousAt (fun x : Species × Vec => dual x.1 l 5/nullDir x.1 5) (sample,v) := by
    simp [nullDir,dual,Wide.left,amount,X]
    fun_prop (disch := norm_num [sample])
  simp only [fee,fixLast,charge,weightsAt,retune] at cg ch ci cj cw ⊢
  apply continuousAt_pi.mpr
  intro j
  fin_cases j <;> simp <;> fun_prop (disch := norm_num [sample])

def augmented (t l d i n z m M o r y b : ℝ) (p : Species) (v : Vec) :=
  loss p t l d i n z m M o (r*amount p) (y*amount p) v + b*(v 5)^2

set_option maxHeartbeats 2500000 in
theorem cont (t l d i n z m M o r y b : ℝ) (v : Vec) :
    ContinuousAt (fun x : Species × Vec => augmented t l d i n z m M o r y b x.1 x.2) (sample,v) := by
  have c : ContinuousAt (fun x : Species × Vec =>
      motion x.1 t l d m M o (r*amount x.1) (y*amount x.1) x.2) (sample,v) := by
    apply continuousAt_pi.mpr
    intro j
    fin_cases j <;> simp [motion,J,F,amount] <;> fun_prop (disch := norm_num [sample])
  have mix (G : Species × Vec → Vec) (e : ContinuousAt G (sample,v)) :
      ContinuousAt (fun x : Species × Vec => splice t (G x) (last l i n z x.2)) (sample,v) := by
    have cg (j : Fin 6) : ContinuousAt (fun x => G x j) (sample,v) := continuousAt_pi.mp e j
    apply continuousAt_pi.mpr
    intro j
    fin_cases j <;> simp [splice,last,RatioCube.Load.last] <;> fun_prop
  have h := mix _ (fee_cont l d i n z v)
  have pair (u w : Species × Vec → Vec) (a : ContinuousAt u (sample,v)) (b : ContinuousAt w (sample,v)) :
      ContinuousAt (fun x => pairing (u x) (w x)) (sample,v) := by
    have ca (j : Fin 6) : ContinuousAt (fun x => u x j) (sample,v) := continuousAt_pi.mp a j
    have cb (j : Fin 6) : ContinuousAt (fun x => w x j) (sample,v) := continuousAt_pi.mp b j
    unfold pairing
    fun_prop
  exact (((pair _ _ h c).neg).sub (by fun_prop : ContinuousAt
    (fun x : Species × Vec => M/100000000*(x.2 5)^2) (sample,v))).add
    (by fun_prop : ContinuousAt (fun x : Species × Vec => b*(x.2 5)^2) (sample,v))

#print axioms cont
end Partition
end
end GlobalEnvZ.Crossing.Net
