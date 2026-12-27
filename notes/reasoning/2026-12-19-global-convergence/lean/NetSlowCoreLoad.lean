import NetSlowCoreMobile
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace SlowCore

open Critical AllCapture
variable {b g d f w q t H : ℝ}

variable {u P : ℝ}

theorem balance (hf : (k 9+k 10)*f-k 9*u=1) (hd : k 0*d=1+k 8*H*(f-u))
    (hg : k 2*g=1+k 1*d) (hb : k 4*b=1+k 3*g) :
    loadX b g d f u (velocity k m E R x) =
      (b+g)*m*E+(b+g+u)*(k 7*x 5)-mobile x-
        k 8*x 0*((f-u)*(H-x 6))-m*loadX b g d f u x := by
  simp [loadX,read,mobile,velocity,envz_field]
  linear_combination -x 0*hd -x 1*hg -x 2*hb -x 7*hf

theorem load_bound (hk : ∀ i, 0 < k i) (he : 0 < E) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (flux : ∀ z ∈ S, k 7*z 5 ≤ P)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f) (pu : 0 ≤ u)
    (hf : (k 9+k 10)*f-k 9*u=1) (hd : k 0*d=1+k 8*H*(f-u))
    (hg : k 2*g=1+k 1*d) (hb : k 4*b=1+k 3*g)
    (ok : ∀ z ∈ S, 0 ≤ (f-u)*(H-z 6)) (x : Species) (hx : x ∈ S) :
    (b+g+d)*x 0+u*x 6 ≤ u*Growth.Y k+
      (b+g+d+f+u*Cut.factor k)*((b+g)*m*E+(b+g+u)*P) := by
  obtain ⟨z,hz,le,eq⟩ := maximum hs hx b g d f u
  rw [balance hf hd hg hb] at eq
  have hn := hs.nonneg z hz
  obtain ⟨a,c⟩ := mobile_bounds pb pg pd pf hn
  have nz : 0 ≤ loadX b g d f u z := add_nonneg
    ((mul_nonneg (add_pos (add_pos pb pg) pd).le (hn 0)).trans a) (mul_nonneg pu (hn 6))
  have lim : mobile z ≤ (b+g)*m*E+(b+g+u)*P := by
    linarith only [eq,mul_nonneg hm nz,mul_nonneg (mul_nonneg (hk 8).le (hn 0)) (ok z hz),
      mul_le_mul_of_nonneg_left (flux z hz) (add_nonneg (add_pos pb pg).le pu)]
  have pk := Cut.factor_pos hk
  unfold loadX at le
  linarith only [le,c,(mobile_bounds pb pg pd pf (hs.nonneg x hx)).1,
    mul_le_mul_of_nonneg_left (active hk he hm hs hw z hz) pu,
    mul_le_mul_of_nonneg_left lim (by positivity : 0 ≤ b+g+d+f+u*Cut.factor k)]

#print axioms load_bound
end SlowCore
end
end GlobalEnvZ.Crossing.Net
