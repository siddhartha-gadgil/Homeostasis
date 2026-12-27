import NetSlowCoreExcess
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

theorem floor_balance (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hx : x ∈ S) :
    ∃ z ∈ S, z 4-z 5 ≤ x 4-x 5 ∧ (m+k 7)*z 5 ≤ 2*k 5*z 3*z 4 := by
  obtain ⟨z,hz,mn⟩ := hs.compact.exists_isMinOn ⟨x,hx⟩
    ((continuous_apply 4).sub (continuous_apply 5)).continuousOn
  obtain ⟨w,hw,cl,dw⟩ := hs.lift z hz
  have loc : IsLocalMin (fun t => w t 4-w t 5) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hw]
    exact mn (cl t)
  have eq := loc.hasDerivAt_eq_zero ((hasDerivAt_pi.mp (dw 0) 4).sub (hasDerivAt_pi.mp (dw 0) 5))
  rw [hw] at eq
  simp [velocity,envz_field] at eq
  have hn := hs.nonneg z hz
  have u : z 4+z 5+z 6+z 7 = R := congrFun (hs.totals z hz) 1
  have r : z 4 ≤ R := by linarith only [u,hn 5,hn 6,hn 7]
  refine ⟨z,hz,mn hx,?_⟩
  linarith only [eq,mul_le_mul_of_nonneg_left r hm,
    mul_nonneg (hk 10).le (hn 7),mul_nonneg (hk 6).le (hn 5)]

theorem floor_size (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hs : Core k m E R S) (hx : x ∈ S) (eh : h = m+k 7)
    (pd : 0 < D) (small : 2*D*h ≤ 1) (sq : 4*(k 5*E)*D*D*h ≤ 1) :
    D*h*E ≤ E+x 4-x 5 := by
  obtain ⟨z,hz,mn,eq⟩ := floor_balance hk hm hs hx
  rw [← eh] at eq
  have ph : 0 < h := eh.symm ▸ add_pos_of_nonneg_of_pos hm (hk 7)
  have a : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (hs.totals z hz) 0
  have n := hs.nonneg z hz
  by_contra! lt
  have u : z 3 < D*h*E := by linarith only [a,mn,lt,n 0,n 1,n 2,n 4,n 7]
  have v : z 4 ≤ D*h*E := by linarith only [a,mn,lt,n 0,n 1,n 2,n 3,n 7]
  have c : E < 2*z 5 := by linarith only [mn,lt,n 4,mul_le_mul_of_nonneg_right small he.le]
  have prod := mul_le_mul u.le v (n 4) (by positivity)
  linarith only [eq,mul_lt_mul_of_pos_left c ph,mul_le_mul_of_nonneg_left prod (hk 5).le,
    mul_le_mul_of_nonneg_right sq (mul_pos ph he).le]

#print axioms floor_balance
#print axioms floor_size
end SlowCore
end
end GlobalEnvZ.Crossing.Net
