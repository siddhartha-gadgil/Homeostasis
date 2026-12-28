import NetSlowCoreAxisRadius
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


open Critical.Copy
variable {ν δ : ℝ}

def normScale (k : Nine.Rates) (M p : ℝ) (z : Species) := pairRadius M p (Copy.D k z)

def pairRate (k : Nine.Rates) (m E R M p : ℝ) (u v : Species) :=
  radiusRate M p (Copy.D k (u-v)) (Copy.D k (velocity k m E R u-velocity k m E R v))

structure PairFrame (k : Nine.Rates) (p ν B M : ℝ) (S : Set Species) : Prop where
  pos : 0 < M
  bound : ∀ u ∈ S, ∀ v ∈ S, PairBounds k p ν B (normScale k M p (u-v)) (u-v)

theorem PairFrame.rate (fr : PairFrame k p ν B M S) (h : PairTest k m E p ν B d S)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S) (hu : u ∈ S) (hv : v ∈ S) :
    |pairRate k m E R M p u v| ≤ d/2*normScale k M p (u-v) := by
  have b := fr.bound u hu v hv
  have eq : envzCons (u-v) = 0 := by rw [map_sub,hs.totals u hu,hs.totals v hv,sub_self]
  have e := (Copy.lift_eq (m := m) (E := E) (R := R) hk u v eq).1
  apply radius_speed fr.pos h.pp
  rw [e]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg hm]
  change _ ≤ p*d/2*normScale k M p (u-v)
  linarith only [h.feedback hk hs hu hv b,mul_le_mul_of_nonneg_left b.scalar hm,
    mul_le_mul_of_nonneg_right h.sm (mul_pos h.pp b.pos).le]

theorem scale_path {X : ℝ → Species} {Y : Species} (pm : 0 < M) (p : ℝ)
    (h : HasDerivAt X Y t) :
    HasDerivAt (fun s => normScale k M p (X s))
      (radiusRate M p (Copy.D k (X t)) (Copy.D k Y)) t :=
  radius_deriv pm p (Copy.derivatives k h).1

#print axioms PairFrame.rate
#print axioms scale_path
end
end GlobalEnvZ.Crossing.Net.SlowCore
