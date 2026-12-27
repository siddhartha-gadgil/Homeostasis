import NetSlowCoreAllPools
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace SlowCore

open Critical AllCapture
open Critical.Cut
variable {b g d f w q t H C D Q T h lo hi : ℝ}

set_option maxHeartbeats 2200000 in
theorem window_cont {o a c e i : Nine.Rates → ℝ}
    (phi : 0 < hi) (po : 0 < o k) (pa : 0 < a k) (pc : 0 < c k)
    (pe : 0 < e k) (pi : 0 < i k)
    (ho : ContinuousAt o k) (ha : ContinuousAt a k) (hc : ContinuousAt c k)
    (he : ContinuousAt e k) (hi' : ContinuousAt i k) :
    ContinuousAt (fun j => windowSize hi (o j) (a j) (c j) (e j) (i j)) k := by
  unfold windowSize
  fun_prop (disch := positivity)

theorem low_cont (hk : ∀ i, 0 < k i) (phi : 0 < hi) :
    ContinuousAt (fun j => lowSize j hi) k := by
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
  have ce := continuous_ceiling hk
  have pc := ceiling_pos hk
  have f := one.div ((c 9).add (c 10)) (add_pos h9 h10).ne'
  have d := (one.add (((c 8).mul ce).mul f)).div (c 0) h0.ne'
  have g := (one.add ((c 1).mul d)).div (c 2) h2.ne'
  have b := (one.add ((c 3).mul g)).div (c 4) h4.ne'
  refine window_cont phi h10 ?_ ?_ ?_ ?_ (c 10) b g d f <;> positivity

#print axioms window_cont
#print axioms low_cont
end SlowCore
end
end GlobalEnvZ.Crossing.Net
