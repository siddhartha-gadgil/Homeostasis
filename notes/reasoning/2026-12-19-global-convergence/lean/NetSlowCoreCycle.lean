import NetSlowCoreRepeat
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

theorem path_fixed (hs : Core k m E R S) (mem : ∀ t, x t ∈ S)
    (dx : ∀ t, HasDerivAt x (velocity k m E R (x t)) t)
    {a : ℝ} (zero : velocity k m E R (x a) = 0) : ∀ t, x t = x 0 := by
  have f := Sensor.smooth_velocity k m E R
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (f := velocity k m E R) hs.compact (fun y _ => by
      obtain ⟨L,W,hW,hl⟩ := (f.contDiffAt (x := y)).exists_lipschitzOnWith
      exact ⟨L,W,mem_nhdsWithin_of_mem_nhds hW,hl⟩)
  have eq : x = fun _ => x a := by
    refine ODE_solution_unique_univ (v := fun _ => velocity k m E R)
      (s := fun _ => S) (fun _ => hL) (fun t => ⟨dx t,mem t⟩) ?_ (t₀ := a) rfl
    intro t
    exact ⟨zero.symm ▸ hasDerivAt_const t (x a),mem a⟩
  exact fun t => (congrFun eq t).trans (congrFun eq 0).symm

theorem cyclic_core {T : ℝ} (per : Function.Periodic x T) (pos : 0 < T)
    (hn : ∀ t, 0 ≤ x t) (con : ∀ t, envzCons (x t) = ![E,R])
    (dx : ∀ t, HasDerivAt x (velocity k m E R (x t)) t) :
    Core k m E R (range x) := by
  have cx : Continuous x := continuous_iff_continuousAt.mpr (fun t => (dx t).continuousAt)
  refine ⟨?_,forall_mem_range.mpr con,forall_mem_range.mpr hn,?_⟩
  · rw [← per.image_Icc pos 0]
    exact isCompact_Icc.image cx
  rintro _ ⟨a,rfl⟩
  refine ⟨fun t => x (t+a),by simp,fun t => mem_range_self _,?_⟩
  intro t
  simpa only [Function.comp_def,one_smul] using
    (dx (t+a)).scomp t ((hasDerivAt_id' t).add_const a)

theorem cyclic_positive (hk : ∀ i, 0 < k i) (hs : Core k m E R (range x))
    (dx : ∀ t, HasDerivAt x (velocity k m E R (x t)) t)
    (nc : ¬ ∀ t, x t = x 0) (e : m = 0) : ∀ z ∈ range x, 0 < Critical.W k z := by
  rintro _ ⟨a,rfl⟩
  have n := hs.nonneg (x a) (mem_range_self _)
  by_contra! h
  have eq := W_zero hk (x a) n (hs.totals _ (mem_range_self _))
    (le_antisymm h (Critical.lower hk _ n).1)
  apply nc
  apply path_fixed hs (fun t => mem_range_self _) dx (a := a)
  rw [eq,e]
  funext i
  fin_cases i <;> norm_num [velocity,envz_field,corner]

#print axioms path_fixed
#print axioms cyclic_positive
end
end GlobalEnvZ.Crossing.Net.SlowCore
