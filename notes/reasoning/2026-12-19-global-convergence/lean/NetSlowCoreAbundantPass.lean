import NetSlowCoreAbundantEscape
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



variable {ι : Type*} {f : Filter ι} [f.NeBot]

theorem pass_derivative {U V : ι → ℝ → ℝ} {a b : ℝ → ℝ}
    (h : ∀ i t, HasDerivAt (U i) (V i t) t)
    (p : ∀ s, Tendsto (fun i => U i s) f (𝓝 (a s)))
    (q : Tendsto (fun z : ι × ℝ => V z.1 z.2) (f ×ˢ 𝓝 t) (𝓝 (b t)))
    (c : ContinuousAt b t) : HasDerivAt a (b t) t := by
  apply hasDerivAt_of_tendstoUniformlyOnFilter (f := U) (f' := V) (l := f)
    _ (Eventually.of_forall fun z => h z.1 z.2) (Eventually.of_forall p)
  apply Metric.tendstoUniformlyOnFilter_iff.mpr
  intro ε pe
  have s : Tendsto (fun z : ι × ℝ => b z.2) (f ×ˢ 𝓝 t) (𝓝 (b t)) :=
    c.tendsto.comp tendsto_snd
  have d := s.dist q
  rw [dist_self] at d
  exact d.eventually (gt_mem_nhds pe)

theorem box_continuous (h : x ∈ pathBox P) : Continuous x := by
  apply continuous_pi
  intro i
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_dist_tendsto_zero.mpr
  have a : Tendsto (fun s : ℝ => 10*P*|s-t|) (𝓝 t) (𝓝 0) := by
    simpa [ContinuousAt] using (show Continuous (fun s : ℝ => 10*P*|s-t|) by fun_prop).continuousAt (x := t)
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun s => by rw [Real.dist_eq]; exact (h.2 i s t).2) a

omit [f.NeBot] in
theorem box_joint {X : ι → ℝ → Species} (h : ∀ n, X n ∈ pathBox P)
    (p : ∀ s i, Tendsto (fun n => X n s i) f (𝓝 (x s i))) (t : ℝ) :
    Tendsto (fun z : ι × ℝ => X z.1 z.2) (f ×ˢ 𝓝 t) (𝓝 (x t)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have a : Tendsto (fun z : ι × ℝ => 10*P*|z.2-t|) (f ×ˢ 𝓝 t) (𝓝 0) := by
    have u : Tendsto (fun s : ℝ => 10*P*|s-t|) (𝓝 t) (𝓝 0) := by
      simpa [ContinuousAt] using (show Continuous (fun s : ℝ => 10*P*|s-t|) by fun_prop).continuousAt (x := t)
    exact u.comp tendsto_snd
  have b : Tendsto (fun z : ι × ℝ => X z.1 t i) (f ×ˢ 𝓝 t) (𝓝 (x t i)) :=
    (p t i).comp tendsto_fst
  apply tendsto_iff_dist_tendsto_zero.mpr
  have l := a.add (tendsto_iff_dist_tendsto_zero.mp b)
  rw [add_zero] at l
  apply squeeze_zero (fun _ => dist_nonneg) _ l
  intro z
  apply (dist_triangle _ (X z.1 t i) _).trans
  exact add_le_add (by rw [Real.dist_eq]; exact ((h z.1).2 i z.2 t).2) le_rfl

#print axioms pass_derivative
#print axioms box_continuous
#print axioms box_joint
end
end GlobalEnvZ.Crossing.Net.SlowCore
