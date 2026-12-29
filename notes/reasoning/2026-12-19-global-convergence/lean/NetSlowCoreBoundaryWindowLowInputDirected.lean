import NetSlowCoreBoundaryWindowLowInputSigned
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace LowInput
open Excess Loose Driven
variable {η M H δ a b g n : ℝ}

open AllCapture
variable {ε U c : ℝ}

theorem directed_span (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hp : Growth.PositiveSteady k m E R v) (dn : 0 ≤ d)
    {q : Fin 6 → ℝ} (hn : 0 ≤ q 0)
    (a : m*q 1+k 0*(q 1-q 0) ≤ k 1*(q 2-q 1))
    (b : m*q 2+k 2*(q 2-q 1) ≤ k 3*(q 3-q 2)+d*(m*E))
    (f : m*q 3+k 4*(q 3-q 2) ≤ d*(m*E)) :
    q 1 ≤ q 0+d*(v 0+v 7) := by
  have x := hp.2 0
  have h := hp.2 7
  have z := hp.2 1
  have t := hp.2 2
  simp [envz_field] at x h z t
  let X := q 1-q 0-d*(v 0+v 7)
  let V := q 2-q 0-d*(v 0+v 7+v 1)
  let Z := q 3-q 0-d*(v 0+v 7+v 1+v 2)
  have e := mul_nonneg hm.le hn
  have j := mul_nonneg dn (mul_pos (hk 7) (hp.1 5)).le
  have dx := congrArg (fun r => d*r) x
  have dh := congrArg (fun r => d*r) h
  have dz := congrArg (fun r => d*r) z
  have dt := congrArg (fun r => d*r) t
  by_contra! bad
  have px : 0 < X := by unfold X; linarith only [bad]
  have xv : X < V := by
    apply lt_of_mul_lt_mul_left _ (hk 1).le
    have g := mul_pos (add_pos hm (hk 0)) px
    unfold X V at *
    linarith only [a,e,dx,dh,g,mul_nonneg dn (mul_pos (hk 0) (hp.1 7)).le]
  have pv := px.trans xv
  have vz : V < Z := by
    apply lt_of_mul_lt_mul_left _ (hk 3).le
    have g := mul_pos hm pv
    have l := mul_lt_mul_of_pos_left xv (hk 2)
    unfold X V Z at *
    linarith only [b,e,dx,dh,dz,j,g,l]
  have g := mul_pos hm (pv.trans vz)
  have l := mul_lt_mul_of_pos_left vz (hk 4)
  unfold V Z at *
  linarith only [f,e,dx,dh,dz,dt,j,g,l]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.directed_span
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
