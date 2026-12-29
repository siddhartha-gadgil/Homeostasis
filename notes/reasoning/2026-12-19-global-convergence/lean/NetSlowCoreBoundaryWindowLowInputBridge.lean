import NetSlowCoreBoundaryWindowLowInputTilted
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
variable {ε U c T P : ℝ}

structure Bridge (k : Nine.Rates) (m E R M a b : ℝ) (S : Set Species) (v : Species) : Prop where
  hk : ∀ i, 0 < k i
  hm : 0 < m
  core : Core k m E R S
  hp : Growth.PositiveSteady k m E R v
  tv : envzCons v = ![E,R]
  pos : 0 < M
  wa : a ∈ Icc (0:ℝ) 1
  target : a*Growth.Y k = v 6
  wb : b ∈ Icc (0:ℝ) 1
  cancel : b*(k 6+k 7+k 5*v 3) = (1-a)*k 7
  fac : Cut.factor k ≤ 3 ∨ ∀ z ∈ S, |Critical.W k z-Critical.W k v+(z-v) 6| ≤ M/10
  bd : ∀ z ∈ S, mag5 (z-v) ≤ M
  sensor : ∀ z ∈ S, ∀ i : Fin 6, i ≤ 3 → |six (z-v) i| ≤ M/40
  cross : ∀ z ∈ S, R*|mobile (z-v)| ≤ v 3*M/40

theorem bridge_error (w : Bridge k m E R M a b S v) (hu : u ∈ S) :
    |coupledRead k a 0 u-coupledRead k a 0 v-(u 6-v 6)| ≤ M/10 ∧
      mag5 (u-v) ≤ |coupledRead k a 0 u-coupledRead k a 0 v|+11*M/40 := by
  have q := w.sensor u hu
  have h : |(u-v) 7| ≤ M/40 := q 0 (by decide)
  have x : |(u-v) 0+(u-v) 7| ≤ M/40 := q 1 (by decide)
  have z : |(u-v) 0+(u-v) 7+(u-v) 1| ≤ M/40 := q 2 (by decide)
  have t : |(u-v) 0+(u-v) 1+(u-v) 2+(u-v) 7| ≤ M/40 := q 3 (by decide)
  have rows : |(u-v) 0| ≤ M/20 ∧ |(u-v) 1| ≤ M/20 ∧ |(u-v) 2| ≤ M/20 := by
    repeat' apply And.intro
    all_goals apply abs_le.mpr; constructor <;> linarith only [abs_le.mp h,abs_le.mp x,abs_le.mp z,abs_le.mp t]
  have l := critical_compare w.hk (w.core.totals _ hu) w.tv q
  have p := w.pos
  have wt := tiny_mul (show a ∈ Icc (0:ℝ) a from ⟨w.wa.1,le_rfl⟩)
    (show |Critical.W k u-Critical.W k v+(u-v) 6| ≤ M/10 by
      rcases w.fac with f|f
      · exact l.trans (by linarith only [mul_le_mul_of_nonneg_right f p.le])
      exact f u hu)
  have bt : 1-β k ∈ Icc (0:ℝ) 1 := by
    have be : β k ≤ 1 := (div_le_one (add_pos (w.hk 9) (w.hk 10))).mpr (by linarith [w.hk 9])
    constructor <;> linarith [be,(Critical.coeff w.hk).2.2.1]
  have g := tiny_mul (show 1-a ∈ Icc (0:ℝ) (1-a) from ⟨sub_nonneg.mpr w.wa.2,le_rfl⟩) (tiny_mul bt h)
  have r : |coupledRead k a 0 u-coupledRead k a 0 v-(u 6-v 6)| ≤ M/10 := by
    unfold coupledRead
    simp only [Pi.sub_apply] at wt g
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp wt,abs_le.mp g,mul_nonneg (sub_nonneg.mpr w.wa.2) p.le]
  refine ⟨r,?_⟩
  unfold mag5 SlowCore.size
  have y : |(u-v) 6| ≤ |coupledRead k a 0 u-coupledRead k a 0 v|+M/10 := by
    rw [Pi.sub_apply,abs_le]
    constructor <;> linarith only [abs_le.mp r,abs_le.mp (le_refl |coupledRead k a 0 u-coupledRead k a 0 v|)]
  linarith only [rows,h,y]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.bridge_error
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
