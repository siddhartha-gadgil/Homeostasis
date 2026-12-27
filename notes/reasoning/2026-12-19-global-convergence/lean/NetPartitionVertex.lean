import NetPartitionTube
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace Partition
open Coupled Coupled.Wide Profile Cube

def scaled (p : Species) (r : ℝ) := r/800*amount p

def corners (p : Species) (t l d i n z m M o : ℝ) :=
  valid p t l d i n z m M o (scaled p 0) (scaled p 0) ∧
  valid p t l d i n z m M o (scaled p 800) (scaled p 0) ∧
  valid p t l d i n z m M o (scaled p 0) (scaled p 800)

def box (p : Species) (t l d i n z : ℝ) :=
  corners p t l d i n z 0 0 1 ∧ corners p t l d i n z 0 1 80 ∧ corners p t l d i n z 1 1 80

variable {l d i n z M o r y : ℝ}

theorem ordinary0 (h : RatioCube.Limit.margin l d i n z m M o r y 0) :
    ∀ᶠ p in 𝓝 sample, valid p 0 l d i n z m M o (scaled p r) (scaled p y) := by
  have a : ∀ᶠ p in 𝓝 sample, ∀ v, 0 ≤ augmented 0 l d i n z m M o (r/800) (y/800) 0 p v := by
    apply neighborhood
    intro v
    rw [agree_zero,div_mul_cancel₀ _ (by norm_num : (800:ℝ) ≠ 0),div_mul_cancel₀ _ (by norm_num : (800:ℝ) ≠ 0)]
    exact h v
  filter_upwards [a] with p hp
  intro v
  simpa only [scaled,augmented,zero_mul,add_zero] using hp v

theorem ordinary1 (h : RatioCube.margin l d i n z m M o r y 0) :
    ∀ᶠ p in 𝓝 sample, valid p 1 l d i n z m M o (scaled p r) (scaled p y) := by
  have a : ∀ᶠ p in 𝓝 sample, ∀ v, 0 ≤ augmented 1 l d i n z m M o (r/800) (y/800) 0 p v := by
    apply neighborhood
    intro v
    rw [agree,div_mul_cancel₀ _ (by norm_num : (800:ℝ) ≠ 0),div_mul_cancel₀ _ (by norm_num : (800:ℝ) ≠ 0)]
    exact h v
  filter_upwards [a] with p hp
  intro v
  simpa only [scaled,augmented,zero_mul,add_zero] using hp v

theorem special (h : RatioCube.margin l d i n z 0 0 1 0 800 1) :
    ∀ᶠ p in 𝓝 sample, valid p 1 l d i n z 0 0 1 (scaled p 0) (scaled p 800) := by
  have a : ∀ᶠ p in 𝓝 sample, ∀ v, 0 ≤ augmented 1 l d i n z 0 0 1 0 1 1 p v := by
    apply neighborhood
    intro v
    rw [agree,zero_mul,one_mul]
    exact h v
  filter_upwards [a,near_pos] with p hp pp
  norm_num [augmented,scaled] at hp ⊢
  exact quotient pp l d i n z hp

#print axioms special
end Partition
end
end GlobalEnvZ.Crossing.Net
