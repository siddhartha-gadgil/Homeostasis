import NetSlowCoreCycle
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

theorem periodic_relax {f : ℝ → ℝ} {T c : ℝ} (per : Function.Periodic f T) (pt : 0 < T)
    (hm : 0 < m) (d : ∀ t, HasDerivAt f (m*(c-f t)) t) (t : ℝ) : f t = c := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr (fun t => (d t).continuousAt)
  have hc : IsCompact (range f) := by
    rw [← per.image_Icc pt 0]
    exact isCompact_Icc.image cf
  obtain ⟨_,⟨a,rfl⟩,mn⟩ := hc.exists_isMinOn (range_nonempty _) continuous_id.continuousOn
  obtain ⟨_,⟨b,rfl⟩,mx⟩ := hc.exists_isMaxOn (range_nonempty _) continuous_id.continuousOn
  have l : IsLocalMin f a := Eventually.of_forall (fun y => mn (mem_range_self y))
  have u : IsLocalMax f b := Eventually.of_forall (fun y => mx (mem_range_self y))
  have a0 := sub_eq_zero.mp ((mul_eq_zero.mp (l.hasDerivAt_eq_zero (d a))).resolve_left hm.ne')
  have b0 := sub_eq_zero.mp ((mul_eq_zero.mp (u.hasDerivAt_eq_zero (d b))).resolve_left hm.ne')
  exact le_antisymm ((show f t ≤ f b from mx (mem_range_self t)).trans_eq b0.symm)
    (a0.trans_le (mn (mem_range_self t)))

theorem cycle_totals {T : ℝ} (per : Function.Periodic x T) (pt : 0 < T)
    (hm : 0 < m) (dx : ∀ t, HasDerivAt x (velocity k m E R (x t)) t)
    (t : ℝ) : envzCons (x t) = ![E,R] := by
  funext i
  refine periodic_relax (f := fun s => envzCons (x s) i) (fun s => by dsimp only; rw [per s]) pt hm ?_ t
  intro s
  have h := hasDerivAt_pi.mp
    (envzCons.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (dx s)) i
  have eq : envzCons (velocity k m E R (x s)) i = m*(![E,R] i-envzCons (x s) i) := by
    fin_cases i <;> simp [envzCons,velocity,envz_field] <;> ring
  rw [← eq]
  exact h

#print axioms cycle_totals
end
end GlobalEnvZ.Crossing.Net.SlowCore
