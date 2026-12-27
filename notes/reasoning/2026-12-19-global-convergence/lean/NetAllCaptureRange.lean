import NetAllCaptureContinuous
import LeanTheory.Design.EnvZCopyAllGrowth
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace AllCapture
open Coupled Coupled.Wide Profile Cube Partition
open Critical Critical.Cut
variable {b g d f l : ℝ}

set_option maxHeartbeats 2400000 in
theorem continuous_cutoff (hk : ∀ i, 0 < k i) (hr : 0 < R) :
    ContinuousAt (fun j => cutoff j R) k := by
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h5 := hk 5
  have h6 := hk 6
  have h7 := hk 7
  have h8 := hk 8
  have h9 := hk 9
  have h10 := hk 10
  have c (i : Fin 11) : ContinuousAt (fun j : Nine.Rates => j i) k :=
    (continuous_apply i).continuousAt
  have one : ContinuousAt (fun _ : Nine.Rates => (1:ℝ)) k := continuousAt_const
  have two : ContinuousAt (fun _ : Nine.Rates => (2:ℝ)) k := continuousAt_const
  have r : ContinuousAt (fun _ : Nine.Rates => R) k := continuousAt_const
  have cm := continuous_limit hk hr
  have cr := continuous_radius hk hr
  have p := (feedback hk (budget hk hr).pos).2.1
  have cd := two.div (c 0) h0.ne'
  have cg := (one.add ((c 1).mul cd)).div (c 2) h2.ne'
  have cb := (one.add ((c 3).mul cg)).div (c 4) h4.ne'
  have cv := cb.add cg
  have cw := cv.add cd
  have cf := ((one.add ((((two.mul (c 9)).add (c 10))).mul cw)).add (c 9)).div (c 10) h10.ne'
  have cl := (cv.add ((cw.add cf).add one)).add one
  have ch := (((one.add ((c 9).div (c 10) h10.ne')).mul r).mul (c 8)).mul ((two.mul cf).add one)
  have cc := (((c 1).add (c 2)).add one).mul (((c 0).add one).add ((c 8).mul r))
  have cq : ContinuousAt (fun j => floorRate j R) k :=
    one.min ((c 7).min ((((c 8).mul (c 1)).mul (r.mul cr)).div cc (by unfold cost; positivity)))
  have ct : ContinuousAt (fun j => threshold j R) k :=
    cr.min (cq.div (cl.add ch) (by unfold fee; positivity))
  exact cm.min (ct.div (one.add (((c 8).mul r).div cm p.ne')) (by positivity))

#print axioms continuous_cutoff
end AllCapture
end
end GlobalEnvZ.Crossing.Net
