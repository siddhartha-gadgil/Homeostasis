import NetAllCaptureGlobal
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

def firstOrder (k : Nine.Rates) : Nine.Rates :=
  Function.update (Function.update k 5 1) 8 1

theorem first_pos (hk : ∀ i, 0 < k i) : ∀ i, 0 < firstOrder k i := by
  intro i
  fin_cases i <;> simp [firstOrder,Function.update] <;> apply hk

theorem gain_eq (k : Nine.Rates) (R : ℝ) :
    WeakCapture.gain (firstOrder k) (k 8*R) = WeakCapture.gain k R := by
  simp [WeakCapture.gain,firstOrder,Function.update]
  ring

theorem radius_eq (k : Nine.Rates) (R : ℝ) :
    WeakCapture.radius (firstOrder k) (k 8*R) = WeakCapture.radius k R := by
  unfold WeakCapture.radius
  rw [gain_eq]
  simp [Cut.limit,fraction,load,slopeBound,firstOrder,Function.update]

theorem floor_eq (k : Nine.Rates) (R : ℝ) :
    floorRate (firstOrder k) (k 8*R) = floorRate k R := by
  unfold floorRate
  rw [radius_eq]
  simp [firstOrder,cost,Function.update]
  congr 3
  ring

theorem normalized (k : Nine.Rates) (R : ℝ) :
    cutoff (firstOrder k) (k 8*R) = cutoff k R := by
  have eq (f : ℝ) : fee (firstOrder k) (k 8*R) f = fee k R f := by
    simp [fee,firstOrder,Function.update]
    ring_nf
    simp
  simp only [cutoff,threshold,eq,radius_eq,floor_eq]
  simp [Cut.limit,slopeBound,fraction,load,firstOrder,Function.update]

theorem bounded {M : ℝ} (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    (hy : m = 0 → Growth.Y k < R) (cap : k 8*R ≤ M)
    (small : k 5*E < cutoff (firstOrder k) M) : ClassGlobal k m E R := by
  have h8 := hk 8
  have hR : R ≤ M/k 8 := (le_div_iff₀ h8).mpr (by rwa [mul_comm])
  apply global_upper hR hk he hr hm hy
  rw [← normalized,show k 8*(M/k 8)=M by field_simp]
  exact small

#print axioms normalized
#print axioms bounded
end AllCapture
end
end GlobalEnvZ.Crossing.Net
