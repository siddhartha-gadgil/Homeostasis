import NetSlowCoreBoundaryUniform
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open LeanTheory.LimitPaths Sensor
open scoped NNReal
variable {z : ℝ → Species}

theorem tail (hm : 0 ≤ m) (h : Flat.Run k m E R z) :
    ∃ f : C(ℝ, Species), f =ᶠ[atTop] z ∧
      (∃ A : Set C(ℝ, Species), IsCompact A ∧ ∀ t, shift t f ∈ A) ∧
      ∀ g : limits f, ∀ t, MapClusterPt (g.val t) atTop z ∧
        HasDerivAt g.val (velocity k m E R (g.val t)) t := by
  obtain ⟨D,box⟩ := common_box k m E R hm {z 0} isCompact_singleton
  let A := Icc (0:Species) (fun _ => E+D+(R+D))
  have c : IsCompact A := isCompact_Icc
  have mem (t) (ht : 0 ≤ t) : z t ∈ A := (box _ rfl h.nn h.d t ht).1
  have hc := (smooth_velocity k m E R).continuous
  obtain ⟨C,hC⟩ := c.exists_bound_of_continuousOn hc.continuousOn
  let L : ℝ≥0 := ⟨C,(norm_nonneg _).trans (hC _ (mem 0 le_rfl))⟩
  have hl : LipschitzOnWith L z (Ici 0) :=
    (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun t => velocity k m E R (z t)) (fun t ht => (h.d t ht).hasDerivWithinAt)
      (fun t ht => hC _ (mem t ht))
  let τ := fun t : ℝ => max 0 t
  have hτ (t : ℝ) : 0 ≤ τ t := le_max_left _ _
  have ht : LipschitzWith 1 τ := LipschitzWith.id.const_max 0
  have hl' : LipschitzWith L (z ∘ τ) := by
    intro t u
    exact (hl (hτ t) (hτ u)).trans (mul_le_mul_right (by simpa using ht t u) _)
  let f : C(ℝ, Species) := ⟨z ∘ τ,hl'.continuous⟩
  have he : f =ᶠ[atTop] z := (eventually_ge_atTop 0).mono fun _ a => congrArg z (max_eq_right a)
  refine ⟨f,he,⟨_,compact_paths A c L,?_⟩,?_⟩
  · intro t
    refine ⟨fun u => mem _ (hτ _),lipschitzWith_iff_dist_le_mul.mpr fun u v => ?_⟩
    simpa only [dist_add_left] using! hl'.dist_le_mul (t+u) (t+v)
  intro g t
  constructor
  · change ClusterPt _ (map z atTop)
    rw [← map_congr he]
    exact cluster f g t
  apply hasDerivAt_pi.mpr
  intro i
  let U : C(Species,ℝ) := ⟨fun x => x i,continuous_apply _⟩
  let G : C(Species,ℝ) := ⟨fun x => velocity k m E R x i,(continuous_apply i).comp hc⟩
  apply equation f U G _ g t
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  rw [show f u = z u from congrArg z (max_eq_right hu.le)]
  apply (hasDerivAt_pi.mp (h.d u hu.le) i).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hu] with v hv
  exact congrArg (fun a => z a i) (max_eq_right (le_of_lt hv))

#print axioms tail
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
