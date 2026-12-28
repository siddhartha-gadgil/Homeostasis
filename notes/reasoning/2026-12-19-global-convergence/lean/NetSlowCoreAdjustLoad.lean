import NetSlowCoreSixUniform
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


theorem adjustable_balance (hd : k 0*d=1) (hg : k 2*g=1+k 1*d)
    (hb : k 4*b=1+k 3*g) :
    loadX b g d f f (velocity k m E R u) =
      (b+g)*m*E+(b+g+f)*(k 7*u 5)-mobile u+(1-k 10*f)*u 7-
        m*loadX b g d f f u := by
  simp [loadX,read,mobile,velocity,envz_field]
  linear_combination -u 0*hd -u 1*hg -u 2*hb

set_option maxHeartbeats 1200000 in
theorem adjustable_load (hm : 0 ≤ m) (he : 0 < E)
    (hs : Core k m E R S) (hu : u ∈ S)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f)
    (hd : k 0*d=1) (hg : k 2*g=1+k 1*d) (hb : k 4*b=1+k 3*g)
    (pc : 0 < c) (lc : c ≤ 1) (cf : c ≤ k 10*f)
    (flux : ∀ z ∈ S, k 7*z 5 ≤ P)
    (out : ∀ z ∈ S, z 6 ≤ Y) :
    c*(b*mobile u-f*Y) ≤ (b+g+d+f)*(b+g+f)*(m*E+P) := by
  obtain ⟨z,hz,le,eqz⟩ := maximum hs hu b g d f f
  rw [adjustable_balance hd hg hb] at eqz
  have n := hs.nonneg z hz
  have p := hs.nonneg u hu
  obtain ⟨a,r⟩ := mobile_bounds pb pg pd pf n
  have nz : 0 ≤ loadX b g d f f z := add_nonneg
    ((mul_nonneg (add_pos (add_pos pb pg) pd).le (n 0)).trans a) (mul_nonneg pf.le (n 6))
  have lim : c*mobile z ≤ (b+g+f)*(m*E+P) := by
    have free : 0 ≤ mobile z-z 7 := by
      unfold mobile
      linarith only [n 0,n 1,n 2]
    linarith only [eqz,mul_nonneg hm nz,
      mul_le_mul_of_nonneg_left (flux z hz) (add_pos (add_pos pb pg) pf).le,
      mul_le_mul_of_nonneg_right lc free,mul_le_mul_of_nonneg_right cf (n 7),
      mul_nonneg pf.le (mul_nonneg hm he.le)]
  have lo : b*mobile u ≤ loadX b g d f f u := by
    unfold mobile loadX read
    linarith only [mul_nonneg (add_pos pg pd).le (p 0),mul_nonneg pg.le (p 1),
      mul_nonneg (add_pos (add_pos pg pd) pf).le (p 7),mul_nonneg pf.le (p 6)]
  have upper : b*mobile u-f*Y ≤ (b+g+d+f)*mobile z := by
    have h := lo.trans le
    unfold loadX at h
    linarith only [h,r,mul_le_mul_of_nonneg_left (out z hz) pf.le]
  linarith only [mul_le_mul_of_nonneg_left upper pc.le,
    mul_le_mul_of_nonneg_left lim (by positivity : 0 ≤ b+g+d+f)]

#print axioms adjustable_load

end
end GlobalEnvZ.Crossing.Net.SlowCore
