import NetSlowCoreAxisPairBounds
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

structure PairTest (k : Nine.Rates) (m E p ν B d : ℝ) (S : Set Species) : Prop where
  pp : 0 < p
  sp : p ≤ 1
  pv : 0 < ν
  sv : ν ≤ 1
  pb : 1 ≤ B
  big : 4 ≤ ν*B
  pd : 0 < d
  sm : m ≤ d/4
  low : 32*k 8*E ≤ k 9+k 10
  margin : ∀ v ∈ S, SensorMargin k v ν d
  gain : ∀ u ∈ S,
    k 8*Critical.β k*(|u 6-Growth.Y k| *(3*B)+E*(2+B)) ≤ p*d/4

theorem PairTest.feedback (h : PairTest k m E p ν B d S) (hk : ∀ i, 0 < k i)
    (hs : Core k m E R S) (hu : u ∈ S) (hv : v ∈ S)
    (bnd : PairBounds k p ν B r (u-v)) :
    |Copy.feedback k u v| ≤ p*d/4*r := by
  have pb := zero_lt_one.trans_le h.pb
  have eq : envzCons (u-v) = 0 := by rw [map_sub,hs.totals u hu,hs.totals v hv,sub_self]
  obtain ⟨a,y⟩ := bnd.physical pb h.pv h.sv h.sp eq
  have n := hs.nonneg v hv
  have t : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun (hs.totals v hv) 0
  have e : v 0 ≤ E := by linarith only [t,n 1,n 2,n 3,n 5,n 7]
  have z := (Critical.coeff hk).2.2.2
  unfold Copy.feedback
  rw [abs_mul,abs_neg,abs_of_pos z]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.gain u hu) bnd.pos.le)
  rw [mul_assoc (k 8*Critical.β k)]
  apply mul_le_mul_of_nonneg_left _ z.le
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul (v 0),abs_of_nonneg (n 0)]
  simp only [Pi.sub_apply] at a y
  linarith only [mul_le_mul_of_nonneg_left a (abs_nonneg (u 6-Growth.Y k)),
    mul_le_mul e y (abs_nonneg _) ((n 0).trans e)]

#print axioms PairTest.feedback
end
end GlobalEnvZ.Crossing.Net.SlowCore
