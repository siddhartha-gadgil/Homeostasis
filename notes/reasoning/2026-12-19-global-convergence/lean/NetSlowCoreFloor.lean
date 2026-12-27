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

variable {u : ℝ}

def score (u : ℝ) (z : Species) := (1-u)*z 3+z 4-u*z 5

theorem floor_balance (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hx : x ∈ S) (pu : 0 < u) (one : u ≤ 1) :
    ∃ z ∈ S, score u z ≤ score u x ∧
      (z 3 ≤ z 5 → u*(m+k 7)*z 5 ≤ 2*k 5*z 3*z 4) := by
  obtain ⟨z,hz,mn⟩ := hs.compact.exists_isMinOn ⟨x,hx⟩
    (show Continuous (score u) by unfold score; fun_prop).continuousOn
  obtain ⟨w,hw,cl,dw⟩ := hs.lift z hz
  have loc : IsLocalMin (fun t => (1-u)*w t 3+w t 4-u*w t 5) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hw]
    exact mn (cl t)
  have dw' := hasDerivAt_pi.mp (dw 0)
  have eq := loc.hasDerivAt_eq_zero ((((dw' 3).const_mul (1-u)).add (dw' 4)).sub
    ((dw' 5).const_mul u))
  rw [hw] at eq
  simp [velocity,envz_field] at eq
  have hn := hs.nonneg z hz
  have r : z 4+z 5+z 6+z 7 = R := congrFun (hs.totals z hz) 1
  refine ⟨z,hz,mn hx,?_⟩
  intro low
  have a : z 3+z 4 ≤ R := by linarith only [r,low,hn 6,hn 7]
  linarith only [eq,mul_le_mul_of_nonneg_left a hm,
    mul_nonneg (mul_nonneg pu.le hm) (hn 3),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr one) (hk 4).le) (hn 2),
    mul_nonneg (hk 10).le (hn 7),mul_nonneg (hk 6).le (hn 5)]

theorem floor_size (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hs : Core k m E R S) (hx : x ∈ S) (eh : h = m+k 7)
    (pu : 0 < u) (one : u ≤ 1)
    (pd : 0 < D) (small : 2*D*h ≤ 1) (sq : 4*(k 5*E*u)*D*D*h ≤ 1) :
    D*h*E*u ≤ E*u+score u x := by
  obtain ⟨z,hz,mn,eq⟩ := floor_balance hk hm hs hx pu one
  rw [← eh] at eq
  have ph : 0 < h := eh.symm ▸ add_pos_of_nonneg_of_pos hm (hk 7)
  have a : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (hs.totals z hz) 0
  have n := hs.nonneg z hz
  by_contra! lt
  have mn' : E*u+score u z < D*h*E*u := by linarith only [mn,lt]
  unfold score at mn'
  have free : z 3+z 4 < D*h*E*u := by
    linarith only [mn',congrArg (fun r => r*u) a,mul_nonneg pu.le (n 0),
      mul_nonneg pu.le (n 1),mul_nonneg pu.le (n 2),mul_nonneg pu.le (n 7)]
  have v : z 4 ≤ D*h*E*u := by linarith only [free,n 3]
  have w : z 3 ≤ D*h*E*u := by linarith only [free,n 4]
  have c : E < 2*z 5 := by
    apply lt_of_mul_lt_mul_right _ pu.le
    linarith only [mn',n 4,mul_nonneg (sub_nonneg.mpr one) (n 3),
      mul_le_mul_of_nonneg_right small (mul_pos he pu).le]
  have low : z 3 ≤ z 5 := by linarith only [a,c,n 0,n 1,n 2,n 7]
  have prod := mul_le_mul w v (n 4) (by positivity)
  linarith only [eq low,mul_lt_mul_of_pos_left c (mul_pos pu ph),
    mul_le_mul_of_nonneg_left prod (hk 5).le,
    mul_le_mul_of_nonneg_right sq (mul_pos (mul_pos ph he) pu).le]

#print axioms floor_balance
#print axioms floor_size
end SlowCore
end
end GlobalEnvZ.Crossing.Net
