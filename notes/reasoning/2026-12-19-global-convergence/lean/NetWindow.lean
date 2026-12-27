import NetGlobal
import VariationTime
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open TauCeti Variation Sensor
variable (q : Model k E R (region m E R))


def window (t : ℝ) (x : Species) := ∫ s in (0:ℝ)..t, (speed k m (q.move s x))^2

theorem smooth_window (t : ℝ) : ContDiff ℝ 2 (window q t) := by
  have c : ContDiff ℝ 2 (fun v : Species × ℝ => q.move v.2 v.1) :=
    q.move_regular.comp (f := fun v : Species × ℝ => (v.2,v.1)) (by fun_prop)
  have f : ContDiff ℝ 2 (fun x : Species => (speed k m x)^2) := by
    unfold speed net V
    fun_prop
  exact (f.comp c).parametric_intervalIntegral

theorem window_rate (t : ℝ) (x : Species) :
    HasDerivAt (fun r => window q t (q.move r x))
      ((speed k m (q.move t x))^2-(speed k m x)^2) 0 := by
  let g := fun r => (speed k m (q.move r x))^2
  have c : Continuous g := by
    have a : Continuous (fun r => q.move r x) :=
      q.move_regular.continuous.comp (f := fun r => (r,x)) (continuous_id.prodMk continuous_const)
    unfold g speed net V
    fun_prop
  let A := fun b => ∫ s in (0:ℝ)..b, g s
  have d (r : ℝ) : HasDerivAt A (g r) r :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 r)
      (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  have e : (fun r => window q t (q.move r x)) = fun r => A (t+r)-A r := by
    funext r
    unfold window A
    simp only [← q.move_add]
    rw [show (fun s => (speed k m (q.move (s+r) x))^2) = (fun s => g (s+r)) from rfl,
      intervalIntegral.integral_comp_add_right,zero_add]
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable 0 r) (c.intervalIntegrable r (t+r)))
  rw [e]
  have a := ((d t).comp_of_eq 0 ((hasDerivAt_id (0:ℝ)).const_add t) (by simp)).sub (d 0)
  simp [g,Function.comp_def,Model.move] at a
  exact a

#print axioms smooth_window
#print axioms window_rate
end
end GlobalEnvZ.Crossing.Net
