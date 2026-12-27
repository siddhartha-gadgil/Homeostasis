import NetSlowCoreFloor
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

theorem mobile_upper (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hs : Core k m E R S) (hx : x ∈ S) (eh : h = m+k 7)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f)
    (hf : (k 9+k 10)*f=1) (hd : k 0*d=1+k 8*ceiling k*f)
    (hg : k 2*g=1+k 1*d) (hb : k 4*b=1+k 3*g)
    (cost : (b+g+d+f)*(b+g) ≤ b*C)
    (out : ∀ z ∈ S, z 6 ≤ ceiling k) : mobile x ≤ C*h*E := by
  obtain ⟨z,hz,le,eq⟩ := maximum hs hx b g d f 0
  have e := balance (H := ceiling k) (u := 0) (x := z) (E := E) (R := R) (m := m)
    (by simpa using hf) (by simpa using hd) hg hb
  rw [e] at eq
  simp only [loadX,zero_mul,add_zero,sub_zero] at eq le
  have n := hs.nonneg z hz
  have a : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (hs.totals z hz) 0
  have c : z 5 ≤ E := by linarith only [a,n 0,n 1,n 2,n 3,n 7]
  obtain ⟨l,u⟩ := mobile_bounds pb pg pd pf n
  have ph : 0 < h := eh.symm ▸ add_pos_of_nonneg_of_pos hm (hk 7)
  have bound : mobile z ≤ (b+g)*h*E := by
    rw [eh]
    linarith only [eq,mul_le_mul_of_nonneg_left c (mul_pos (add_pos pb pg) (hk 7)).le,
      mul_nonneg hm ((mul_nonneg (add_pos (add_pos pb pg) pd).le (n 0)).trans l),
      mul_nonneg (mul_nonneg (hk 8).le (n 0)) (mul_nonneg pf.le (sub_nonneg.mpr (out z hz)))]
  have nx := hs.nonneg x hx
  have lower : b*mobile x ≤ read b g d f x := by
    unfold mobile read
    linarith only [mul_nonneg (add_pos pg pd).le (nx 0),mul_nonneg pg.le (nx 1),
      mul_nonneg (add_pos (add_pos pg pd) pf).le (nx 7)]
  apply le_of_mul_le_mul_left _ pb
  linarith only [lower,le,u,mul_le_mul_of_nonneg_left bound (add_pos (add_pos (add_pos pb pg) pd) pf).le,
    mul_le_mul_of_nonneg_right cost (mul_pos ph he).le]

theorem free_floor (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hs : Core k m E R S) (hx : x ∈ S) (eh : h = m+k 7)
    (pl : 0 < lo) (l : lo ≤ k 5*E) (pD : 0 < D) (small : 2*D*h ≤ 1) (sq : 4*lo*D*D*h ≤ 1)
    (reserve : 2*q ≤ lo*(D-C)) (bound : mobile x ≤ C*h*E) :
    2*(q*h) ≤ k 5*(x 3+x 4) := by
  have ph : 0 < h := eh.symm ▸ add_pos_of_nonneg_of_pos hm (hk 7)
  have a : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun (hs.totals x hx) 0
  let u := lo/(k 5*E)
  have p := mul_pos (hk 5) he
  have pu : 0 < u := div_pos pl p
  have one : u ≤ 1 := (div_le_one p).mpr l
  have eu : k 5*E*u = lo := mul_div_cancel₀ _ p.ne'
  have low := floor_size hk hm he hs hx eh pu one pD small (by rwa [eu])
  have z : (D-C)*h*E*u ≤ x 3+x 4 := by
    unfold mobile at bound
    unfold score at low
    linarith only [congrArg (fun r => r*u) a,mul_le_mul_of_nonneg_right bound pu.le,low]
  rw [← eu] at reserve
  linarith only [mul_le_mul_of_nonneg_left z (hk 5).le,mul_le_mul_of_nonneg_right reserve ph.le]

#print axioms mobile_upper
#print axioms free_floor
end SlowCore
end
end GlobalEnvZ.Crossing.Net
