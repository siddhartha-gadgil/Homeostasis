import NetSlowCoreSeven
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace SlowCore

open Critical AllCapture
variable {b g d f w q t H : ℝ}
variable {P η ρ L : ℝ}
open Critical.Cut

theorem continuous_ceiling (hk : ∀ i, 0 < k i) : ContinuousAt ceiling k := by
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
  have y : ContinuousAt Growth.Y k := by
    unfold Growth.Y envzACRValue
    fun_prop (disch := positivity)
  have l : ContinuousAt Cut.factor k := by
    unfold Cut.factor Sensor.ratio Critical.β
    fun_prop (disch := positivity)
  have f := one.div (c 10) h10.ne'
  have d := one.div (c 0) h0.ne'
  have g := (one.add ((c 1).mul d)).div (c 2) h2.ne'
  have b := (one.add ((c 3).mul g)).div (c 4) h4.ne'
  have v := b.add g
  exact y.add (((((v.add d).add f).add (f.mul l)).mul (v.add (v.add f))).div
    ((c 8).mul f) (by positivity))

set_option maxHeartbeats 2200000 in
theorem continuous_radius (hk : ∀ i, 0 < k i) (pl : 0 < L) :
    ContinuousAt (fun j => radius j L) k := by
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
  have four : ContinuousAt (fun _ : Nine.Rates => (4:ℝ)) k := continuousAt_const
  have eight : ContinuousAt (fun _ : Nine.Rates => (8:ℝ)) k := continuousAt_const
  have half : ContinuousAt (fun _ : Nine.Rates => L/2) k := continuousAt_const
  have pc := ceiling_pos hk
  have f := one.div ((c 9).add (c 10)) (add_pos h9 h10).ne'
  have d := (one.add (((c 8).mul (continuous_ceiling hk)).mul f)).div (c 0) h0.ne'
  have g := (one.add ((c 1).mul d)).div (c 2) h2.ne'
  have b := (one.add ((c 3).mul g)).div (c 4) h4.ne'
  have v := b.add g
  have w := v.add d
  have q := half.min (one.div (two.mul (w.add f)) (by
    simp only [Pi.mul_apply,Pi.add_apply,Pi.div_apply]
    positivity))
  have t := b.min ((q.mul b).div (four.mul (c 10)) (by
    simp only [Pi.mul_apply]
    positivity))
  exact one.min (((q.mul t).div ((four.mul v).add (eight.mul t)) (by
    simp only [Pi.mul_apply,Pi.add_apply,Pi.div_apply]
    positivity)).min
    (((q.mul t).mul w).div (((two.mul ((two.mul w).add f)).mul (w.add f)).mul
      (two.mul v)) (by positivity)))

#print axioms continuous_radius
end SlowCore
end
end GlobalEnvZ.Crossing.Net
