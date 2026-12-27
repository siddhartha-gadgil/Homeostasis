import NetAllCaptureNormalize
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
theorem continuous_limit (hk : ∀ i, 0 < k i) (hr : 0 < R) :
    ContinuousAt (fun j => Cut.limit j (fraction j R)) k := by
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
  have p := (budget hk hr).pos
  have c : ContinuousAt (fun j => fraction j R) k := by
    unfold fraction load
    fun_prop (disch := positivity)
  have a := (feedback hk p).1
  unfold Cut.limit
  have t : ContinuousAt (fun j => slopeBound j (fraction j R)) k := by
    unfold slopeBound
    fun_prop (disch := positivity)
  exact (c.pow 5 |>.div_const 2).div
    (continuousAt_const.add (continuousAt_const.div t a.ne')) (by positivity)

set_option maxHeartbeats 2800000 in
theorem continuous_radius (hk : ∀ i, 0 < k i) (hr : 0 < R) :
    ContinuousAt (fun j => WeakCapture.radius j R) k := by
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
  have r : ContinuousAt (fun _ : Nine.Rates => R) k := continuousAt_const
  have cf := one.div ((c 9).add (c 10)) (add_pos h9 h10).ne'
  have cd := (one.add (((c 8).mul r).mul cf)).div (c 0) h0.ne'
  have cg := (one.add ((c 1).mul cd)).div (c 2) h2.ne'
  have cb := (one.add ((c 3).mul cg)).div (c 4) h4.ne'
  have cl := one.div (c 7) h7.ne'
  have cv := cb.add cg
  have cw := cv.add cd
  have g : ContinuousAt (fun j => WeakCapture.gain j R) k := by
    exact one.add ((c 8).mul ((((cw.add cf).add cl).mul
      ((cv.mul r).add ((cv.add cl).mul r))).div cw (by positivity)))
  exact (continuous_limit hk hr).div g (WeakCapture.positive hk hr).ne'

#print axioms continuous_radius
end AllCapture
end
end GlobalEnvZ.Crossing.Net
