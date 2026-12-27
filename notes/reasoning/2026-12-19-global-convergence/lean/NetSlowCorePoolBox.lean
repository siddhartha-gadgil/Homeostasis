import NetSlowCoreWindowCont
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

set_option maxHeartbeats 1800000 in
theorem pool_cont (hk : ∀ i, 0 < k i) (phi : 0 < hi) :
    ContinuousAt (fun j => poolSize j hi) k := by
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
  have q := one.min ((low_cont hk phi).div two (show (2:ℝ) ≠ 0 by norm_num))
  have m : ContinuousAt (fun _ : Nine.Rates => hi) k := continuousAt_const
  have d := two.div (c 0) h0.ne'
  have g := (one.add ((c 1).mul d)).div (c 2) h2.ne'
  have b := (one.add ((c 3).mul g)).div (c 4) h4.ne'
  have v := b.add g
  have w := v.add d
  have f := ((one.add (((two.mul (c 9)).add (c 10)).mul w)).add (c 9)).div (c 10) h10.ne'
  have z := (w.add f).add one
  exact q.min ((q.div (m.mul ((two.mul f).add one))
    (by simp only [Pi.mul_apply,Pi.add_apply,Pi.div_apply]; positivity)).min
    ((q.mul (b.min f)).div (z.mul (v.add z)) (by unfold top; positivity)))

theorem pool_box {a z : ℝ} (pa : 0 < a) (az : a ≤ z) (phi : 0 < hi) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : Nine.Rates, (∀ i, 0 < k i) →
      (∀ i, i < 5 ∨ 8 < i → a ≤ k i ∧ k i ≤ z) →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
        k 8*E ≤ hi → k 7 < δ*min 1 (k 5*E) → ClassGlobal k m E R := by
  obtain ⟨j,hj,mn⟩ := box_min pa az (fun k => poolSize k hi) (fun _ h => pool_cont h phi)
  refine ⟨poolSize j hi,(all_pools hj phi).1,?_⟩
  intro k hk bounds E R m he hr hm hy cap small
  have id : seven (seven k) = seven k := by funext i; fin_cases i <;> rfl
  apply (all_pools (seven_pos hk) phi).2 k hk id.symm E R m he hr hm hy cap
  exact small.trans_le (mul_le_mul_of_nonneg_right (mn k hk bounds)
    (le_min zero_le_one (mul_pos (hk 5) he).le))

#print axioms pool_cont
#print axioms pool_box
end SlowCore
end
end GlobalEnvZ.Crossing.Net
