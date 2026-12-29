import NetSlowCoreBoundaryWindowLowInputDirectedReserve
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

theorem directed_global (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 < m)
    (slow : 8*SlowCore.speed k E R ≤ m)
    (test : (9*m*k 1+supplyCost k m*(8*k 0+9*m))*SlowCore.speed k E R ≤
      m*k 1*(k 10+m) ∨ feed k m*(8*k 0+9*m) ≤ k 1*(k 10+m)) :
    Cut.ClassGlobal k m E R := by
  obtain ⟨v,hp⟩ := Growth.equilibrium_exists hk hm he hr
  have tp := Critical.equilibrium_totals hm _ hp.2
  have small : 8*v 7 ≤ v 0 := by
    rcases test with l|l
    · exact directed_reserve hk he hm hp l
    have f : 0 < feed k m := div_pos (mul_pos (hk 2) (hk 4)) (add_pos (add_pos (hk 3) (hk 4)) hm)
    have sp : 8*(feed k m*(k 0+m)) ≤ spareExit k m := by
      unfold spareExit
      linarith only [l]
    have g : 8*(k 8*v 6) ≤ k 9+k 10+m := by
      apply le_of_mul_le_mul_left _ (mul_pos f (add_pos (hk 0) hm))
      linarith only [growth_gain hk hm hp,mul_le_mul_of_nonneg_right sp (mul_pos (hk 8) (hp.1 6)).le]
    have h := hp.2 7
    simp [envz_field] at h
    apply le_of_mul_le_mul_left _ (add_pos (add_pos (hk 9) (hk 10)) hm)
    linarith only [h,mul_le_mul_of_nonneg_right g (hp.1 0).le]
  apply Cut.class_global hk he hr hm.le (by intro e; exact (hm.ne' e).elim)
  intro S hs _ u hu w hw
  have eq (z) (hz : z ∈ S) := directed_collapse hk he hr hm (core_with hs hp tp) hp tp slow small (mem_insert v S)
    (mem_insert_of_mem _ hz)
  exact (eq u hu).trans (eq w hw).symm
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.directed_global
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
