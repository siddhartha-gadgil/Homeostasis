import NetSlowCoreAxisSupplyOutput
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}

variable {e h Y P U s : ℝ}



theorem supply_sensor (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (hu : u ∈ S)
    (bu : ∀ z ∈ S, |Cut.total (z-v)| ≤ U) (bh : ∀ z ∈ S, |(z-v) 7| ≤ H)
    (fast : (k 10+supplyRate k m)*H ≤ m*U) :
    (k 0+m)*|(u-v) 0+(u-v) 7| ≤ k 0*H+2*k 1*U := by
  obtain ⟨q,n,b,e,f,g⟩ := axis_losses hk hs hp hu bu bh
  have h := (abs_nonneg _).trans (bh u hu)
  have a := hk 2
  have d := hk 3
  have j := hk 4
  have p : 0 < supplyRate k m := by unfold supplyRate; positivity
  have s : k 10*H ≤ m*U := by linarith only [fast,mul_nonneg p.le h]
  have r : q 2 ≤ q 1+U := by
    by_contra! bad
    have t : U ≤ q 2 := by linarith only [bad,n 1]
    have l : q 3 ≤ q 2 := by
      by_contra! neg
      linarith only [s,g,mul_le_mul_of_nonneg_left (t.trans neg.le) hm,
        mul_lt_mul_of_pos_left neg j]
    linarith only [f,s,mul_le_mul_of_nonneg_left t hm,mul_le_mul_of_nonneg_left l d.le,
      mul_lt_mul_of_pos_left bad a]
  have t : |(u-v) 0+(u-v) 7| ≤ q 1 := by simpa [axisRow,offsetSix,six] using b u hu 1
  linarith only [e,mul_le_mul_of_nonneg_left r (hk 1).le,
    mul_le_mul_of_nonneg_left t (add_nonneg (hk 0).le hm)]

#print axioms supply_sensor

end
end GlobalEnvZ.Crossing.Net.SlowCore
