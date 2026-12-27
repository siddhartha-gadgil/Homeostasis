import VariationMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}
namespace Model
variable (q : Model k E R (region m E R)) {ι : Type} [Fintype ι]

theorem lift_joint : Continuous (Function.uncurry q.liftFlow) := by
  have a : Continuous (fun p : ℝ × Bundle => q.move p.1 p.2.1) :=
    q.move_regular.continuous.comp (f := fun p : ℝ × Bundle => (p.1,p.2.1)) (by fun_prop)
  have b : Continuous (fun p : ℝ × Bundle => q.push (-p.1) (q.move p.1 p.2.1)) :=
    q.push_regular.continuous.comp (f := fun p : ℝ × Bundle => (-p.1,q.move p.1 p.2.1))
      (continuous_fst.neg.prodMk a)
  have l := a.prodMk ((show Continuous (fun p : ℝ × Bundle => p.2.2) by fun_prop).clm_comp b)
  exact l

def window (G : Bundle → ℝ) (t : ℝ) (u : Bundle) := ∫ s in (0:ℝ)..t, G (q.liftFlow s u)

theorem window_cont {G : Bundle → ℝ} (h : Continuous G) (t : ℝ) :
    Continuous (q.window G t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun u s => G (q.liftFlow s u)) (h.comp (q.lift_joint.comp (f := fun p : Bundle × ℝ => (p.2,p.1)) continuous_swap)) 0 t

theorem window_deriv {G : Bundle → ℝ} (h : Continuous G) (t : ℝ) (u : Bundle) :
    HasDerivAt (fun r => q.window G t (q.liftFlow r u))
      (G (q.liftFlow t u) - G u) 0 := by
  let g := fun r => G (q.liftFlow r u)
  have c : Continuous g := h.comp (q.lift_joint.comp
    (f := fun r => (r,u)) (continuous_id.prodMk continuous_const))
  let A := fun b => ∫ s in (0:ℝ)..b, g s
  have d (r : ℝ) : HasDerivAt A (g r) r :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 r)
      (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  have e : (fun r => q.window G t (q.liftFlow r u)) = fun r => A (t+r) - A r := by
    funext r
    unfold window A
    simp only [← q.lift_add]
    rw [show (fun s => G (q.liftFlow (s+r) u)) = (fun s => g (s+r)) from rfl,
      intervalIntegral.integral_comp_add_right,zero_add]
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable 0 r) (c.intervalIntegrable r (t+r)))
  rw [e]
  have a := ((d t).comp_of_eq 0 ((hasDerivAt_id (0:ℝ)).const_add t) (by simp)).sub (d 0)
  simp [g,Function.comp_def] at a
  exact a

#print axioms window_deriv

end Model
end
end GlobalEnvZ.Variation
