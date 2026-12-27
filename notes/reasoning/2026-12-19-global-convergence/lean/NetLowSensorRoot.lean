import NetLowSensor
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace LowSensor
open Coupled Coupled.Wide Profile Cube Partition
variable {a y z t c h e r : ℝ}

theorem root (hy : 0 < y) (he : 0 < E) (hz : 0 < z) (ht : 0 < t)
    (hc : 0 < c) (hh : 0 < h) (ch : c+h ≤ 6)
    (pe : 0 < e) (le : e ≤ 1/200) (lo : 3*y ≤ R) (hi : R ≤ 5*y)
    (small : 4*E ≤ e*a) :
    ∃ s r : ℝ, 0 < s ∧ s ≤ e*y ∧ 0 < r ∧ r ≤ 4*y ∧
      envzCons (state s z t c h a y r) = ![E,R] := by
  let b := 1+z+t+c+h
  let w := fun x : ℝ => R-y-(c+h)*x
  let f := fun x : ℝ => (b*x-E)*w x+a*x
  have pb : 0 < b := by unfold b; positivity
  have bound (x : ℝ) (hx : x ∈ Icc 0 (e*y)) : 0 < w x ∧ w x ≤ 4*y := by
    unfold w
    have h1 := mul_le_mul ch hx.2 hx.1 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right le hy.le
    constructor <;> linarith [mul_nonneg (add_pos hc hh).le hx.1]
  have h0 : f 0 < 0 := by
    simp only [f,mul_zero,zero_sub,add_zero,neg_mul]
    exact neg_neg_of_pos (mul_pos he (bound 0 ⟨le_rfl,by positivity⟩).1)
  have big : 0 ≤ f (e*y) := by
    obtain ⟨p,q⟩ := bound (e*y) ⟨by positivity,le_rfl⟩
    unfold f
    linarith only [mul_pos (mul_pos pb (mul_pos pe hy)) p,
      mul_le_mul_of_nonneg_left q he.le,mul_le_mul_of_nonneg_right small hy.le]
  have cf : Continuous f := by unfold f w; fun_prop
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc (by positivity : 0 ≤ e*y)
    cf.continuousOn (show (0:ℝ) ∈ Icc (f 0) (f (e*y)) from ⟨h0.le,big⟩)
  have ps := lt_of_le_of_ne hs.1 (by intro e0; subst s; exact h0.ne eq)
  obtain ⟨pr,qr⟩ := bound s hs
  refine ⟨s,w s,ps,hs.2,pr,qr,?_⟩
  ext j
  fin_cases j <;> simp [envzCons,state]
  · unfold f b at eq
    field_simp
    linarith only [eq]
  · unfold w
    ring

#print axioms root
end LowSensor
end
end GlobalEnvZ.Crossing.Net
