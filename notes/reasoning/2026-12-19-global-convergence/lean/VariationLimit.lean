import VariationSingular
open Set Metric
namespace GlobalEnvZ.Variation

theorem exact_chain {X : Type} [TopologicalSpace X] [T2Space X] {K : Set X}
    (hk : IsCompact K) {a : X → ℝ} (ha : Continuous a)
    {f : X → X → ℝ} (hf : Continuous (Function.uncurry f))
    (h : ∀ b : ℝ, 0 < b → ∃ z : ℤ → X, a (z 0) = 1 ∧
      ∀ i, z i ∈ K ∧ f (z i) (z (i+1)) ≤ b) :
    ∃ z : ℤ → X, a (z 0) = 1 ∧ ∀ i, z i ∈ K ∧ f (z i) (z (i+1)) ≤ 0 := by
  let P : Set (ℤ → X) := univ.pi (fun _ => K)
  have kp : IsCompact P := isCompact_univ_pi (fun _ => hk)
  let T := fun b : Set.Ioi (0:ℝ) =>
    P ∩ ({z : ℤ → X | a (z 0) = 1} ∩ ⋂ i : ℤ, {z | f (z i) (z (i+1)) ≤ b.val})
  have d : Directed (· ⊇ ·) T := by
    intro b c
    refine ⟨min b c,?_,?_⟩ <;> rintro z ⟨hz,eq,u⟩ <;>
      refine ⟨hz,eq,mem_iInter.mpr (fun i => ?_)⟩
    · exact le_trans (mem_iInter.mp u i) (min_le_left b.val c.val)
    · exact le_trans (mem_iInter.mp u i) (min_le_right b.val c.val)
  have ne (b) : (T b).Nonempty := by
    obtain ⟨z,eq,u⟩ := h b.val b.property
    exact ⟨z,fun i _ => (u i).1,eq,mem_iInter.mpr (fun i => (u i).2)⟩
  have kt (b) : IsCompact (T b) :=
    kp.inter_right ((isClosed_eq (ha.comp (continuous_apply 0)) continuous_const).inter
      (isClosed_iInter (fun i => isClosed_le (hf.comp (f := fun z : ℤ → X => (z i,z (i+1)))
        ((continuous_apply i).prodMk (continuous_apply (i+1)))) continuous_const)))
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    T d ne kt (fun b => (kt b).isClosed)
  have one := mem_iInter.mp hz ⟨1,show (0:ℝ) < 1 by norm_num⟩
  refine ⟨z,one.2.1,fun i => ⟨one.1 i trivial,le_of_forall_pos_le_add ?_⟩⟩
  intro ε he
  rw [zero_add]
  exact mem_iInter.mp (mem_iInter.mp hz ⟨ε,he⟩).2.2 i

#print axioms exact_chain
end GlobalEnvZ.Variation
