import NetSlowCoreThinConeWeights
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


variable {ω : ℝ}

set_option maxHeartbeats 3500000 in
theorem cone_sensor (hk : ∀ i, 0 < k i) (w : ExchangeWindow k P)
    (nu : 0 ≤ u 0) (nv : 0 ≤ v 6)
    (low : k 8*v 6 ≤ 2*P^4*(k 9+k 10)) (dn : 0 ≤ D)
    (out : k 8*u 0*|Cut.total (u-v)| ≤ (k 9+k 10)*D)
    (flux : k 7*|(u-v) 5| ≤ g*D) (gg : 2*P*g ≤ 1)
    (bd : ∀ i, |coneRow ω (u-v) i| ≤ coneWeights P i*D)
    (i : Fin 5) (ne : i ≠ 4)
    (eq : |coneRow ω (u-v) i| = coneWeights P i*D) :
    sg (coneRow ω (u-v) i)*coneRow ω (vel k m E R u v) i+
      m*(coneWeights P i*D) ≤ -g*D := by
  let c := sg (coneRow ω (u-v) i)
  have hit : c*coneRow ω (u-v) i = coneWeights P i*D := (AllCapture.hit _).trans eq
  have top (j) : c*coneRow ω (u-v) j ≤ coneWeights P j*D :=
    (AllCapture.under _ _).trans (bd j)
  have fl : c*(k 7*(u-v) 5) ≤ g*D := by
    apply (AllCapture.under _ _).trans
    rwa [abs_mul,abs_of_pos (hk 7)]
  have pp := zero_lt_one.trans_le w.unit
  have ag : 2*g ≤ k 0 := le_of_mul_le_mul_left (by linarith only [gg,w.a]) pp
  have cg : 2*g ≤ k 2 := le_of_mul_le_mul_left (by linarith only [gg,w.c]) pp
  have fg : 2*g ≤ k 4 := le_of_mul_le_mul_left (by linarith only [gg,w.fi]) pp
  have og : 2*g ≤ k 10 := le_of_mul_le_mul_left (by linarith only [gg,w.oi]) pp
  have non : 0 ≤ coneBase P*D := by unfold coneBase; positivity
  change c*_+_ ≤ _
  rw [← hit,← mul_assoc m, mul_comm m c,mul_assoc,← mul_add]
  fin_cases i
  · have e : coneRow ω (vel k m E R u v) 0+m*coneRow ω (u-v) 0 =
        k 8*v 6*(coneRow ω (u-v) 1-coneRow ω (u-v) 0)+k 8*u 0*Cut.total (u-v)-
        (k 9+k 10+k 8*u 0)*coneRow ω (u-v) 0 := by
      simp [coneRow,six,vel,velocity,envz_field,Cut.total]; ring
    have a : c*coneRow ω (u-v) 0 = coneBase P*D := hit
    have b : c*coneRow ω (u-v) 1 ≤ (coneBase P+4*P^2)*D := top 1
    have r : c*(k 8*u 0*Cut.total (u-v)) ≤ (k 9+k 10)*D := by
      apply (AllCapture.under _ _).trans
      rwa [abs_mul,abs_of_nonneg (mul_nonneg (hk 8).le nu)]
    have z : c*(coneRow ω (u-v) 1-coneRow ω (u-v) 0) ≤ 4*P^2*D := by linarith only [a,b]
    have p : 1 ≤ P^6 := one_le_pow₀ w.unit
    change c*(coneRow ω (vel k m E R u v) 0+m*coneRow ω (u-v) 0) ≤ _
    rw [e,mul_sub,mul_add,← mul_assoc c (k 9+k 10+k 8*u 0),mul_comm c (k 9+k 10+k 8*u 0),
      mul_assoc (k 9+k 10+k 8*u 0),a]
    have rem := mul_nonneg (mul_nonneg (hk 8).le nu) non
    unfold coneBase at rem ⊢
    linarith only [r,rem,mul_le_mul_of_nonneg_left z (mul_nonneg (hk 8).le nv),
      mul_le_mul_of_nonneg_right low (by positivity : 0 ≤ 4*P^2*D),
      mul_le_mul_of_nonneg_right p (mul_nonneg (add_pos (hk 9) (hk 10)).le dn),
      mul_le_mul_of_nonneg_right og dn,mul_nonneg (hk 9).le dn,mul_nonneg (hk 10).le dn]
  · have a : c*coneRow ω (u-v) 1 = (coneBase P+4*P^2)*D := hit
    have b : c*coneRow ω (u-v) 0 ≤ coneBase P*D := top 0
    have d : c*coneRow ω (u-v) 2 ≤ (coneBase P+4*P^2+2*P)*D := top 2
    have z := mul_le_mul_of_nonneg_left (show P^2*D ≥ D by
      simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ w.unit (n := 2)) dn) (hk 0).le
    simp [coneRow,six,vel,velocity,envz_field] at a b d ⊢
    linarith only [z,mul_le_mul_of_nonneg_right ag dn,mul_nonneg (hk 0).le dn,
      mul_le_mul_of_nonneg_right w.ba (mul_nonneg pp.le dn),
      mul_le_mul_of_nonneg_left b (hk 0).le,mul_le_mul_of_nonneg_left d (hk 1).le,
      congrArg (fun r => (k 0+k 1)*r) a]
  · have a : c*coneRow ω (u-v) 2 = (coneBase P+4*P^2+2*P)*D := hit
    have b : c*coneRow ω (u-v) 1 ≤ (coneBase P+4*P^2)*D := top 1
    have d : c*coneRow ω (u-v) 3 ≤ (coneBase P+4*P^2+2*P+1)*D := top 3
    simp [coneRow,six,mobile,vel,velocity,envz_field] at a b d fl ⊢
    linarith only [fl,mul_le_mul_of_nonneg_right cg dn,mul_le_mul_of_nonneg_right w.dc dn,
      mul_le_mul_of_nonneg_right w.unit (mul_nonneg (hk 2).le dn),
      mul_le_mul_of_nonneg_left b (hk 2).le,mul_le_mul_of_nonneg_left d (hk 3).le,
      congrArg (fun r => (k 2+k 3)*r) a]
  · have a : c*coneRow ω (u-v) 3 = (coneBase P+4*P^2+2*P+1)*D := hit
    have b : c*coneRow ω (u-v) 2 ≤ (coneBase P+4*P^2+2*P)*D := top 2
    simp [coneRow,six,mobile,vel,velocity,envz_field] at a b fl ⊢
    linarith only [fl,mul_le_mul_of_nonneg_right fg dn,mul_le_mul_of_nonneg_left b (hk 4).le,
      congrArg (fun r => k 4*r) a]
  · exact False.elim (ne rfl)

#print axioms cone_sensor
end
end GlobalEnvZ.Crossing.Net.SlowCore
