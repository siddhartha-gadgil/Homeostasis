import NetSlowCoreAxisFilter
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


theorem axis_drift (k : Nine.Rates) (m E R : ℝ) (z v : Species) :
    Cut.total (vel k m E R z v) =
      -(m*Cut.total (z-v))-(-k 7)*(z-v) 5-k 10*(z-v) 7 := by
  simp [vel,velocity,envz_field,Cut.total]
  ring

set_option maxHeartbeats 1600000 in
theorem paired_filters (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (hu : u ∈ S)
    (pl : 0 < l) (pg : 0 < g) (rate : 4*g ≤ l)
    (pb : 0 < b) (pf : 0 < f) (rate' : 4*f ≤ b)
    (tr : Tracks k m E R S v 5 (-k 7) g l ε)
    (tr' : Tracks k m E R S v 7 (k 10) f b ε)
    (small : 8*ε ≤ (g+f)*M) (bd : ∀ z ∈ S, |Cut.total (z-v)| ≤ M)
    (hit : |Cut.total (u-v)| = M) (eq : Cut.total (vel k m E R u v) = 0) :
    M = 0 := by
  have mn := (abs_nonneg _).trans (bd u hu)
  let D := m*M+(g*M+ε)+(f*M+ε)
  have der (z) (hz : z ∈ S) : |Cut.total (vel k m E R z v)| ≤ D := by
    have x := filter_bound hs hp hz pl pg.le tr bd
    have y := filter_bound hs hp hz pb pf.le tr' bd
    rw [axis_drift]
    apply (abs_sub _ _).trans
    apply add_le_add _ y
    apply (abs_sub _ _).trans
    rw [abs_neg,abs_mul,abs_of_nonneg hm]
    exact add_le_add (mul_le_mul_of_nonneg_left (bd z hz) hm) x
  have a := filter_lag hs hp hu pl pg.le rate tr der
  have c := filter_lag hs hp hu pb pf.le rate' tr' der
  rw [axis_drift] at eq
  have e : (m+g+f)*Cut.total (u-v) =
      -(axisSignal 5 (-k 7) g (u-v)+axisSignal 7 (k 10) f (u-v)) := by
    unfold axisSignal
    linarith only [eq]
  have t := congrArg abs e
  rw [abs_mul,abs_of_pos (by positivity : 0 < m+g+f),hit,abs_neg] at t
  have r := t.le.trans ((abs_add_le _ _).trans (add_le_add a c))
  unfold D at r
  by_contra ne
  have mp := lt_of_le_of_ne mn (Ne.symm ne)
  linarith only [small,r,mul_pos (add_pos pg pf) mp,mul_nonneg hm mn]

#print axioms paired_filters
end
end GlobalEnvZ.Crossing.Net.SlowCore
