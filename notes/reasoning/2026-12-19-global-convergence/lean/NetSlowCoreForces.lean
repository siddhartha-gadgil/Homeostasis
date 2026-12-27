import NetSlowCoreSensor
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

set_option maxHeartbeats 1400000 in
theorem forces {Q : ℝ} (qQ : q ≤ Q) (hk : ∀ i, 0 < k i) (hs : Core k m E R S) (hx : x ∈ S) (hp : p ∈ S)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f) (pw : 0 < w)
    (hf : (k 9+k 10)*f=1) (hd : k 0*d=1+k 8*H*f)
    (hg : k 2*g=1+k 1*d) (hb : k 4*b=1+k 3*g)
    (pt : 0 < t) (pq : 0 < q) (tb : t ≤ b)
    (safe : 2*Q*(b+g+d+f) ≤ 1) (exit : 2*q ≤ k 6+k 7 ∨ (2*w ≤ t ∧ 2*q ≤ k 5*(x 4+p 3+p 4+x 3)/2))
    (slow : w ≤ t ∨ 2*w*k 5*(R+E) ≤ t*(k 6+k 7))
    (j1 : 2*(b+g)*k 7 ≤ Q*w) (j2 : 4*t*k 7 ≤ q*w) (o : 4*t*k 10 ≤ q*b)
    (hy : p 6 ≤ H) (small : 2*(2*(b+g+d)+f)*k 8*x 0 ≤ Q*t) :
    Forces k m E R b g d f w t q x p := by
  unfold Forces
  intro z v D lt
  have bnd : width b g d f z ≤ D := le_max_left _ _
  have c : w*|z 5| ≤ D := by
    rw [← abs_of_pos pw,← abs_mul]
    exact le_max_right _ _
  have a := (sandwich pb pg pd pf z).1.trans bnd
  have s : t*|Cut.total z| ≤ D := by
    rw [abs_mul,abs_of_pos pt] at lt
    exact lt.le
  have y : b*|z 7| ≤ D := by
    apply le_trans _ a
    apply mul_le_mul_of_nonneg_left _ pb.le
    unfold size
    linarith [abs_nonneg (z 0),abs_nonneg (z 1),abs_nonneg (z 2)]
  refine ⟨?_,?_,?_⟩
  · have e : Cut.total v + m*Cut.total z = k 7*z 5-k 10*z 7 := by
      simp [v,vel,velocity,envz_field,z,Cut.total]
      ring
    rw [e,abs_mul,abs_of_pos pt]
    apply le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) pt.le)
    rw [abs_mul,abs_mul,abs_of_pos (hk 7),abs_of_pos (hk 10)]
    linarith only [mul_le_mul_of_nonneg_right j2 (abs_nonneg (z 5)),
      mul_le_mul_of_nonneg_right o (abs_nonneg (z 7)),mul_le_mul_of_nonneg_left c pq.le,
      mul_le_mul_of_nonneg_left y pq.le]
  · intro eq
    have pos := pq.trans_le qQ
    have u : 2*Q*D ≤ size z := by
      rw [← eq]
      apply le_trans (mul_le_mul_of_nonneg_left (sandwich pb pg pd pf z).2 (by positivity))
      linarith only [mul_le_mul_of_nonneg_right safe (size_pos z)]
    have h := sensor hk hs hx hp pb pg pd pf hf hd hg hb hy
    change support b g d f z v+m*width b g d f z ≤
      -size z+(b+g)*k 7*|z 5|+(2*(b+g+d)+f)*k 8*x 0*|Cut.total z| at h
    rw [eq] at h
    linarith only [h,u,mul_le_mul_of_nonneg_right qQ ((abs_nonneg _).trans lt.le),
      mul_le_mul_of_nonneg_left c pos.le,mul_le_mul_of_nonneg_left s pos.le,
      mul_le_mul_of_nonneg_right j1 (abs_nonneg (z 5)),
      mul_le_mul_of_nonneg_right small (abs_nonneg (Cut.total z))]
  intro eq
  have cmp : t*max (size z) |Cut.total z| ≤ w*|z 5| := by
    rw [← abs_of_pos pw,← abs_mul,eq,mul_max_of_nonneg _ _ pt.le]
    exact max_le ((mul_le_mul_of_nonneg_right tb (size_pos z)).trans a) s
  rw [← eq]
  exact c_bound hk hs hx hp pw exit slow cmp

#print axioms forces
end SlowCore
end
end GlobalEnvZ.Crossing.Net
