import VariationAreaTime
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory
namespace Transverse
variable (q : Model k E R (region m E R))

theorem joint : Continuous (Function.uncurry q.tangentFlow) := by
  have c : Continuous (fun p : ℝ × Pair => (p.1,p.2.1)) := continuous_fst.prodMk continuous_snd.fst
  exact (q.move_regular.continuous.comp c).prodMk
    ((q.push_regular.continuous.comp c).clm_apply continuous_snd.snd)

theorem add (s t : ℝ) (u : Pair) :
    q.tangentFlow (s+t) u = q.tangentFlow s (q.tangentFlow t u) := by
  simp only [Model.tangentFlow,q.move_add,q.push_add,ContinuousLinearMap.comp_apply]

@[simp] theorem origin (u : Pair) : q.tangentFlow 0 u = u := by
  simp [Model.tangentFlow,Model.move]

def window (G : Pair → ℝ) (t : ℝ) (u : Pair) := ∫ s in (0:ℝ)..t, G (q.tangentFlow s u)

theorem window_cont {G : Pair → ℝ} (h : Continuous G) (t : ℝ) :
    Continuous (window q G t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun u s => G (q.tangentFlow s u)) (h.comp ((joint q).comp (f := fun p : Pair × ℝ => (p.2,p.1)) continuous_swap)) 0 t

theorem window_deriv {G : Pair → ℝ} (h : Continuous G) (t : ℝ) (u : Pair) :
    HasDerivAt (fun r => window q G t (q.tangentFlow r u))
      (G (q.tangentFlow t u) - G u) 0 := by
  let g := fun r => G (q.tangentFlow r u)
  have c : Continuous g := h.comp ((joint q).comp
    (f := fun r => (r,u)) (continuous_id.prodMk continuous_const))
  let A := fun b => ∫ s in (0:ℝ)..b, g s
  have d (r : ℝ) : HasDerivAt A (g r) r :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 r)
      (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  have e : (fun r => window q G t (q.tangentFlow r u)) = fun r => A (t+r) - A r := by
    funext r
    unfold window A
    simp only [← add q]
    rw [show (fun s => G (q.tangentFlow (s+r) u)) = (fun s => g (s+r)) from rfl,
      intervalIntegral.integral_comp_add_right,zero_add]
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable 0 r) (c.intervalIntegrable r (t+r)))
  rw [e]
  have a := ((d t).comp_of_eq 0 ((hasDerivAt_id (0:ℝ)).const_add t) (by simp)).sub (d 0)
  simp [g,Function.comp_def] at a
  exact a

#print axioms window_deriv

end Transverse
end
end GlobalEnvZ.Variation
