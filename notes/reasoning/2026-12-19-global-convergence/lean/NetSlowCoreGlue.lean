import NetSlowCoreSoft
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section

variable {X : Type*} [TopologicalSpace X] {S T : Set X} {d : ℂ}
  {z : X → ℂ} {f g : X → ℝ}

theorem down_glue (hs : IsCompact S) (ns : S.Nonempty) (ht : IsCompact T)
    (hz : Continuous z) (hf : Continuous f) (hg : Continuous g)
    (localFit : ∀ x ∈ T, ∃ F, Down d F ∧ f x < F (z x) ∧ ∀ y ∈ S, F (z y) < g y) :
    ∃ F, Down d F ∧ (∀ x ∈ T, f x < F (z x)) ∧ ∀ y ∈ S, F (z y) < g y := by
  refine ht.induction_on (p := fun U => ∃ F, Down d F ∧ (∀ x ∈ U, f x < F (z x)) ∧
    ∀ y ∈ S, F (z y) < g y) ?_ ?_ ?_ ?_
  · obtain ⟨m,hm,mn⟩ := hs.exists_isMinOn ns hg.continuousOn
    exact ⟨fun _ => g m-1,⟨contDiff_const,fun _ _ _ => le_rfl⟩,by simp,
      fun _ hy => lt_of_lt_of_le (sub_lt_self _ zero_lt_one) (mn hy)⟩
  · rintro U V sub ⟨F,hF,l,r⟩
    exact ⟨F,hF,fun x hx => l x (sub hx),r⟩
  · rintro U V ⟨F,hF,l,r⟩ ⟨G,hG,l',r'⟩
    let m (x : X) := g x-max (F (z x)) (G (z x))
    have cm : Continuous m := hg.sub ((hF.1.continuous.comp hz).max (hG.1.continuous.comp hz))
    obtain ⟨y,hy,mn⟩ := hs.exists_isMinOn ns cm.continuousOn
    have pos : 0 < m y := sub_pos.mpr (max_lt (r y hy) (r' y hy))
    have p := half_pos pos
    refine ⟨_,hF.merge hG p,?_,?_⟩
    · rintro x (hx|hx)
      · exact (l x hx).trans_le ((le_max_left _ _).trans (soft_bounds p _ _).1)
      exact (l' x hx).trans_le ((le_max_right _ _).trans (soft_bounds p _ _).1)
    intro x hx
    apply (soft_bounds p _ _).2.trans_lt
    have e : m y/2 < g x-max (F (z x)) (G (z x)) := (half_lt_self pos).trans_le (mn hx)
    linarith only [e]
  intro x hx
  obtain ⟨F,hF,l,r⟩ := localFit x hx
  exact ⟨{y | f y < F (z y)},mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt hf (hF.1.continuous.comp hz)).mem_nhds l),F,hF,fun _ h => h,r⟩

#print axioms down_glue
end
end GlobalEnvZ.Crossing.Net.SlowCore
