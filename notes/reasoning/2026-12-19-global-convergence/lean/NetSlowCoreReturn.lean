import NetSlowCoreNoLoop
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

theorem first_hit {a r : ℝ} (dx : ∀ t, HasDerivAt x (velocity k m E R (x t)) t)
    (ha : velocity k m E R (x a) ≠ 0) (lt : a < r) (eq : x a = x r) :
    ∃ b, a < b ∧ x a = x b ∧ ∀ t, a < t → t < b → x a ≠ x t := by
  have h := (dx a).tendsto_slope.eventually (isOpen_ne.mem_nhds ha)
  obtain ⟨ε,pe,near⟩ := Metric.mem_nhdsWithin_iff.mp h
  have far (t : ℝ) (at' : a < t) (e : x a = x t) : a+ε ≤ t := by
    by_contra! l
    have u : t ∈ Metric.ball a ε := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr at')]
      linarith
    have n : slope x a t ≠ 0 := near ⟨u,at'.ne'⟩
    exact n (by simp [slope_def_module,e])
  have cx : Continuous x := continuous_iff_continuousAt.mpr (fun t => (dx t).continuousAt)
  have cs : IsCompact (Icc (a+ε) r ∩ {t | x a = x t}) :=
    isCompact_Icc.inter_right (isClosed_eq continuous_const cx)
  obtain ⟨b,⟨hb,e⟩,min⟩ := cs.exists_isMinOn ⟨r,⟨far r lt eq,le_rfl⟩,eq⟩ continuous_id.continuousOn
  refine ⟨b,lt_of_lt_of_le (lt_add_of_pos_right _ pe) hb.1,e,?_⟩
  intro t at' l u
  exact l.not_ge (min (show t ∈ Icc (a+ε) r ∩ {s | x a = x s} from
    ⟨⟨far t at' u,l.le.trans hb.2⟩,u⟩))

set_option maxHeartbeats 800000 in
theorem return_shift (hs : Core k m E R S) (mem : ∀ t, x t ∈ S)
    (dx : ∀ t, HasDerivAt x (velocity k m E R (x t)) t)
    {i j : ℝ} (e : x i = x j) (a : ℝ) : x a = x (a+(j-i)) := by
  have f := Sensor.smooth_velocity k m E R
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (f := velocity k m E R) hs.compact (fun y _ => by
      obtain ⟨L,W,hW,hl⟩ := (f.contDiffAt (x := y)).exists_lipschitzOnWith
      exact ⟨L,W,mem_nhdsWithin_of_mem_nhds hW,hl⟩)
  have eq : x = fun t => x (t+(j-i)) := by
    apply ODE_solution_unique_univ (v := fun _ => velocity k m E R)
      (s := fun _ => S) (fun _ => hL) (fun t => ⟨dx t,mem t⟩) _ (t₀ := i)
    · simpa using e
    intro t
    refine ⟨?_,mem _⟩
    simpa only [Function.comp_def,one_smul] using
      (dx (t+(j-i))).scomp t ((hasDerivAt_id' t).add_const (j-i))
  exact congrFun eq a

#print axioms first_hit
#print axioms return_shift
end
end GlobalEnvZ.Crossing.Net.SlowCore
