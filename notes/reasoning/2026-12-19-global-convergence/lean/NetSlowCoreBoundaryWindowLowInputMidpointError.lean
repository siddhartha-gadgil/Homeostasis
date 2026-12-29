import NetSlowCoreBoundaryWindowLowInputMidpointRate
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


def magnify (k : Nine.Rates) := 1+Cut.factor k

theorem magnify_one (hk : ∀ i, 0 < k i) : 1 ≤ magnify k := by
  exact le_add_of_nonneg_right (add_pos (add_pos one_pos (Critical.coeff hk).1)
    (Critical.coeff hk).2.2.1).le

theorem midpoint_error (hk : ∀ i, 0 < k i) (hs : Core k m E R S) (hv : v ∈ S)
    (hu : u ∈ S) (wa : a ∈ Icc (0:ℝ) 1)
    (bd : ∀ i : Fin 6, i ≤ 3 → |six (u-v) i| ≤ d) :
    |dev k a 0 v u-(u 6-v 6)| ≤ magnify k*d := by
  have q := critical_compare (u:=u) (v:=v) hk (hs.totals _ hu) (hs.totals _ hv) bd
  have h : |(u-v) 7| ≤ d := bd 0 (by decide)
  have hn : 0 ≤ d := (abs_nonneg ((u-v) 7)).trans h
  have wt := tiny_mul (show a ∈ Icc (0:ℝ) a from ⟨wa.1,le_rfl⟩) q
  have bt : 1-β k ∈ Icc (0:ℝ) 1 := by
    have be : β k ≤ 1 := (div_le_one (add_pos (hk 9) (hk 10))).mpr (by linarith [hk 9])
    constructor <;> linarith only [be,(Critical.coeff hk).2.2.1]
  have g := tiny_mul (show 1-a ∈ Icc (0:ℝ) (1-a) from ⟨sub_nonneg.mpr wa.2,le_rfl⟩) (tiny_mul bt h)
  have p : d ≤ magnify k*d := by linarith only [mul_le_mul_of_nonneg_right (magnify_one hk) hn]
  have r := mul_le_mul_of_nonneg_left p (sub_nonneg.mpr wa.2)
  change |Critical.W k u-Critical.W k v+(u-v) 6| ≤ magnify k*d at q
  unfold magnify at r ⊢
  unfold dev coupledRead
  simp only [Pi.sub_apply] at wt g
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp wt,abs_le.mp g,r]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.midpoint_error
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
