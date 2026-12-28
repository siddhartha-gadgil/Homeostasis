import NetSlowCoreBoundaryOutput
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open LeanTheory.LimitPaths
open scoped NNReal
abbrev Frame := Nine.Rates × ℝ × ℝ × ℝ × Species
abbrev Point := Frame × Species
def field (q : Point) : Species :=
  velocity q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.2

theorem field_cont : Continuous field := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [field,velocity,envz_field] <;> fun_prop

def paths (K : Set Point) : Set C(ℝ, Point) :=
  {f | ∀ t, f t ∈ K ∧ (f t).1 = (f 0).1 ∧
    HasDerivAt (fun u => (f u).2) (field (f t)) t}

theorem closed_deriv {X : Type} [MetricSpace X] [LocallyCompactSpace X]
    (G H : C(X, ℝ)) {l : Filter C(ℝ, X)} [l.NeBot] {g : C(ℝ, X)}
    (lim : Tendsto id l (𝓝 g))
    (der : ∀ᶠ f in l, ∀ u, HasDerivAt (fun t => H (f t)) (G (f u)) u) (t : ℝ) :
    HasDerivAt (fun u => H (g u)) (G (g t)) t := by
  have comp (F : C(X, ℝ)) : Tendsto (fun f => F.comp f) l (𝓝 (F.comp g)) :=
    (continuous_const.compCM continuous_id).continuousAt.tendsto.comp lim
  have hl := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp (comp G)
  refine hasDerivAt_of_tendstoLocallyUniformlyOn (s := univ)
    (f := fun (f : C(ℝ, X)) u => H (f u)) (g := fun u => H (g u))
    (g' := fun u => G (g u)) (f' := fun (f : C(ℝ, X)) u => G (f u))
    isOpen_univ hl.tendstoLocallyUniformlyOn ?_ ?_ (mem_univ t)
  · exact der.mono fun f hf u _ => hf u
  exact fun u _ => (continuous_eval_const u).continuousAt.tendsto.comp (comp H)

theorem paths_closed {K : Set Point} (hc : IsClosed K) : IsClosed (paths K) := by
  apply isClosed_of_closure_subset
  intro g hg
  let l := 𝓝[paths K] g
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hg
  have lim : Tendsto id l (𝓝 g) := nhdsWithin_le_nhds
  have ev : ∀ᶠ f in l, f ∈ paths K := self_mem_nhdsWithin
  have at_t (t : ℝ) : Tendsto (fun f : C(ℝ, Point) => f t) l (𝓝 (g t)) :=
    (continuous_eval_const t).continuousAt.tendsto.comp lim
  intro t
  refine ⟨hc.mem_of_tendsto (at_t t) (ev.mono fun f hf => (hf t).1),
    tendsto_nhds_unique_of_eventuallyEq (at_t t).fst_nhds (at_t 0).fst_nhds
      (ev.mono fun f hf => (hf t).2.1),hasDerivAt_pi.mpr ?_⟩
  intro i
  let G : C(Point, ℝ) := ⟨fun q => field q i,(continuous_apply i).comp field_cont⟩
  let H : C(Point, ℝ) := ⟨fun q => q.2 i,(continuous_apply i).comp continuous_snd⟩
  exact closed_deriv G H lim (ev.mono fun f hf u => hasDerivAt_pi.mp (hf u).2.2 i) t

#print axioms paths_closed

theorem paths_compact {K : Set Point} (hc : IsCompact K) : IsCompact (paths K) := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn field_cont.continuousOn
  let L : ℝ≥0 := ⟨max C 0,le_max_right _ _⟩
  apply (compact_paths K hc L).of_isClosed_subset (paths_closed hc.isClosed)
  intro f hf
  refine ⟨fun t => (hf t).1,?_⟩
  have der (t : ℝ) : HasDerivAt f ((0 : Frame),field (f t)) t := by
    have z : HasDerivAt (fun u => (f u).1) 0 t := by
      rw [show (fun u => (f u).1) = (fun _ => (f 0).1) from funext fun u => (hf u).2.1]
      exact hasDerivAt_const _ _
    exact z.prodMk (hf t).2.2
  rw [← lipschitzOnWith_univ]
  apply (convex_univ (𝕜 := ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun t _ => (der t).hasDerivWithinAt)
  intro t _
  change ‖((0 : Frame),field (f t))‖ ≤ max C 0
  simpa [Prod.norm_def] using (hC _ (hf t).1).trans (le_max_left C 0)

#print axioms paths_compact
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
