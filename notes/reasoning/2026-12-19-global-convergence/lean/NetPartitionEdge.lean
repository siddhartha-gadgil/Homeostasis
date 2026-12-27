import NetPartitionMatrix
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace Partition
open Coupled Coupled.Wide Profile Cube

set_option maxHeartbeats 3500000 in
theorem orth (hp : ∀ j, 0 < p j) (l d : ℝ) (v : Vec) :
    pairing (tilt (dual p l) d) (motion p 1 l d 0 0 1 0 (amount p) v) = 0 := by
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have h4 := hp 4
  have h5 := hp 5
  have h6 := hp 6
  have h7 := hp 7
  norm_num [pairing,tilt,dual,Wide.left,motion,F,J,amount]
  field_simp
  ring

theorem null (hp : ∀ j, 0 < p j) (l d b : ℝ) (v : Vec) :
    motion p 1 l d 0 0 1 0 (amount p) (v+b • nullDir p) =
    motion p 1 l d 0 0 1 0 (amount p) v := by
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have h4 := hp 4
  have h5 := hp 5
  have h6 := hp 6
  have h7 := hp 7
  ext i
  fin_cases i <;> norm_num [motion,F,J,nullDir,amount,U,Y,X] <;> field_simp <;> ring_nf
  simp

theorem annihilate (a u w : Vec) (b : ℝ) (h : pairing a u = 0) :
    -pairing (w+b • a) u = -pairing w u := by
  simp [pairing] at h ⊢
  linear_combination -b*h

theorem shift (hp : ∀ j, 0 < p j) (l d i n z b : ℝ) (v : Vec) :
    loss p 1 l d i n z 0 0 1 0 (amount p) (v+b • nullDir p) =
    loss p 1 l d i n z 0 0 1 0 (amount p) v := by
  have h := orth hp l d v
  unfold loss
  rw [one,one,add_fee,match_edge hp,null hp]
  rw [annihilate _ _ _ b h]
  simp

theorem quotient (hp : ∀ j, 0 < p j) (l d i n z : ℝ)
    (h : ∀ v : Vec, 0 ≤ loss p 1 l d i n z 0 0 1 0 (amount p) v + (v 5)^2) :
    valid p 1 l d i n z 0 0 1 0 (amount p) := by
  intro v
  have nz : nullDir p 5 ≠ 0 := neg_ne_zero.mpr (add_pos (hp 4) (hp 5)).ne'
  specialize h (v+(-v 5/nullDir p 5) • nullDir p)
  rw [shift hp] at h
  simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ nz,
    add_neg_cancel,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] using h

#print axioms quotient
end Partition
end
end GlobalEnvZ.Crossing.Net
