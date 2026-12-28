import NetSlowCoreLimit
import NetSlowCoreAperiodic
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {L : ℝ}

theorem projected_zero (hs : Core k m E R S) (pl : 0 < L) (plane : PlaneBound S L)
    (sgn : Signs k m E R b g d β S) {u : Species} (hu : u ∈ S)
    (fv : vdot k m E R b g d β u = 0) (fc : velocity k m E R u 5 = 0) :
    velocity k m E R u = 0 := by
  obtain ⟨y,hy,ys,dy⟩ := hs.lift u hu
  have hd := dy 0
  rw [hy] at hd
  have dv := corrected_deriv (k := k) (b := b) (g := g) (d := d) (β := β) hd
  rw [hy] at dv
  have dc := hasDerivAt_pi.mp hd 5
  funext i
  have di := hasDerivAt_pi.mp hd i
  let P := (1+L)*2
  have l : |velocity k m E R u i| ≤ P*(|vdot k m E R b g d β u|+|velocity k m E R u 5|) := by
    apply le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope_zero.mp di).abs
      (((hasDerivAt_iff_tendsto_slope_zero.mp dv).abs.add
        (hasDerivAt_iff_tendsto_slope_zero.mp dc).abs).const_mul P)
    filter_upwards with t
    simp only [smul_eq_mul,abs_mul]
    have e := (plane_coords hs plane _ (ys (0+t)) _ (ys 0) i).trans
      (mul_le_mul_of_nonneg_left (sgn _ (ys (0+t)) _ (ys 0)).1 (by positivity : 0 ≤ 1+L))
    unfold P
    linarith only [mul_le_mul_of_nonneg_left e (abs_nonneg t⁻¹)]
  rw [fv,fc,abs_zero,add_zero,mul_zero] at l
  exact abs_nonpos_iff.mp l

theorem stationary_unique (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    {u v : Species} (hu : u ∈ S) (hv : v ∈ S)
    (du : velocity k m E R u = 0) (dv : velocity k m E R v = 0) : u = v := by
  have su := Critical.interior hk he hr hm u (hs.totals u hu) (hs.nonneg u hu) (fun h => hw h u hu) du
  have sv := Critical.interior hk he hr hm v (hs.totals v hv) (hs.nonneg v hv) (fun h => hw h v hv) dv
  rcases hm.eq_or_lt with h|h
  · subst m
    exact closed_unique k E R hk u v su sv (hs.totals _ hu) (hs.totals _ hv)
  exact (Growth.unique_equilibrium hk h he hr).unique su sv

#print axioms projected_zero
#print axioms stationary_unique
end
end GlobalEnvZ.Crossing.Net.SlowCore
