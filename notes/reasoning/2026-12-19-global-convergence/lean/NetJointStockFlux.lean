import NetJointStockLow
import LeanTheory.Design.EnvZCopyAllGrowth
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace JointStock

open Critical Critical.Cut WeakCapture
variable {b g d f l : ℝ}

theorem flux (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S) (hx : x ∈ S) :
    k 7*x 5 ≤ k 5*E*R := by
  obtain ⟨z,hz,mx⟩ := hs.compact.exists_isMaxOn ⟨x,hx⟩ (continuous_apply 5).continuousOn
  obtain ⟨w,hw,cl,dw⟩ := hs.lift z hz
  have loc : IsLocalMax (fun t => w t 5) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hw]
    exact mx (cl t)
  have eq := loc.hasDerivAt_eq_zero (hasDerivAt_pi.mp (dw 0) 5)
  rw [hw] at eq
  simp [velocity,envz_field] at eq
  have hn := hs.nonneg z hz
  have a : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (hs.totals z hz) 0
  have u : z 4+z 5+z 6+z 7 = R := congrFun (hs.totals z hz) 1
  have p3 : z 3 ≤ E := by linarith [hn 0,hn 1,hn 2,hn 5,hn 7]
  have p4 : z 4 ≤ R := by linarith [hn 5,hn 6,hn 7]
  apply (mul_le_mul_of_nonneg_left (show x 5 ≤ z 5 from mx hx) (hk 7).le).trans
  linarith only [eq,mul_nonneg hm (hn 5),mul_nonneg (hk 6).le (hn 5),
    mul_le_mul_of_nonneg_left (mul_le_mul p3 p4 (hn 4) ((hn 3).trans p3)) (hk 5).le]

theorem regulate {P : ℝ} (_hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (bound : ∀ z ∈ S, k 7*z 5 ≤ P) (hs : Core k m E R S) (hx : x ∈ S)
    (pf : 0 < f) (hf : k 9*f = k 10/2) :
    ∃ z ∈ S, (1+f)*x 6 ≤ (1+f)*z 6+z 7 ∧
      f*(k 8*z 0)*z 6 + k 10/2*z 7 ≤ (1+f)*P := by
  obtain ⟨z,hz,mx⟩ := hs.compact.exists_isMaxOn ⟨x,hx⟩
    (show Continuous (fun z : Species => (1+f)*z 6+z 7) by fun_prop).continuousOn
  obtain ⟨w,hw,cl,dw⟩ := hs.lift z hz
  refine ⟨z,hz,(le_add_of_nonneg_right (hs.nonneg x hx 7)).trans (mx hx),?_⟩
  have loc : IsLocalMax (fun t => (1+f)*w t 6+w t 7) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hw]
    exact mx (cl t)
  have eq := loc.hasDerivAt_eq_zero (((hasDerivAt_pi.mp (dw 0) 6).const_mul (1+f)).add
    (hasDerivAt_pi.mp (dw 0) 7))
  rw [hw] at eq
  simp [velocity,envz_field] at eq
  have hn := hs.nonneg z hz
  linarith only [eq,congrArg (fun a => a*z 7) hf,
    mul_le_mul_of_nonneg_left (bound z hz) (add_pos zero_lt_one pf).le,
    mul_nonneg hm (hn 7),mul_nonneg (mul_nonneg (add_pos zero_lt_one pf).le hm) (hn 6)]

#print axioms flux
#print axioms regulate
end JointStock
end
end GlobalEnvZ.Crossing.Net
