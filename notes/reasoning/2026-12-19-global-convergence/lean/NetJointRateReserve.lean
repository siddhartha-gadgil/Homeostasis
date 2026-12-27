import NetJointRateRatio
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace JointRate
open Coupled Coupled.Wide Profile Cube Dose

theorem reserve {L B E' R' : ℝ} (hs : 0 < s) (hl : 1 ≤ L)
    (hk : ∀ j, 0 < k j) (hm : 0 < m)
    (hp : Growth.PositiveSteady k m E R (ref s L B))
    (px : ∀ j, 0 < x j) (tx : envzCons x = ![E',R']) (le : R' ≤ 11/10*R) :
    D k m x ≤ 5*U k m x := by
  have a := (balances hp).phosphatase
  simp [ref] at a
  have q : k 9+k 10+m = k 8*((200*L-1)*s) := by
    apply mul_right_cancel₀ hs.ne'
    linarith only [a]
  have t := congrFun tx 1
  simp [envzCons] at t
  have r := (amounts hm hp).2
  have u : x 6 ≤ 5*((200*L-1)*s) := by
    linarith only [le,t,r,px 4,px 5,px 7,mul_le_mul_of_nonneg_right hl hs.le,hs]
  have b : H k m x ≤ 5*x 0 := by
    unfold H
    apply (div_le_iff₀ (add_pos (add_pos (hk 9) (hk 10)) hm)).mpr
    rw [q]
    linarith only [mul_le_mul_of_nonneg_left u (mul_pos (hk 8) (px 0)).le]
  unfold D U
  linarith only [mul_le_mul_of_nonneg_left b hm.le,mul_pos (hk 0) (px 0)]

theorem correction {u w v t : ℝ} (hu : 0 < u) (h : Within (1+t) w (u+v))
    (ht : 0 ≤ t) (le : t ≤ 1/1000) (hv : v ≤ 5*u) :
    ∃ d, Within (1+12*t) d 1 ∧ w*d = u+v*d := by
  have a : |w-(u+v)| ≤ 6*t*u := by
    apply (h.rel ht).trans
    linarith only [mul_le_mul_of_nonneg_right hv ht]
  have l : u/2 ≤ w-v := by
    linarith only [(abs_le.mp a).1,mul_le_mul_of_nonneg_right le hu.le,hu]
  have p : 0 < w-v := by linarith
  refine ⟨u/(w-v),⟨div_pos hu p,one_pos,?_,?_⟩,?_⟩
  · apply (div_le_iff₀ p).mpr
    linarith only [(abs_le.mp a).1,mul_le_mul_of_nonneg_left l ht]
  · rw [← mul_div_assoc]
    apply (le_div_iff₀ p).mpr
    linarith only [(abs_le.mp a).2,mul_nonneg ht hu.le]
  field_simp [p.ne']
  ring

#print axioms reserve
#print axioms correction
end JointRate
end
end GlobalEnvZ.Crossing.Net
